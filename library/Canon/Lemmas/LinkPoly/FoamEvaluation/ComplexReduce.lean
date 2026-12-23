/-
Equalities between composites of the maps of two foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsDegree
import Canon.LinkPoly.FoamEvaluation.FoamMap

/-!
# Composites of two foam maps

The composite of the maps of two foams is known from the product of their colour matrices.  An
entry of the product is a sum over pairs of colourings that fit together, and the weight of a pair
is read off the weight of a closed stack of four foams.  So equal or cancelling weights of such
stacks give equal or vanishing composites.

* `GlFoam.StateSpace.foamMap_comp_eq_of_colourMatrix`: composites from colour matrices.
* `GlFoam.FoamBetween.colourMatrix_mul_eq`: the products from the weights of closed stacks.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace FoamBetween

variable {N : ℕ} {Γ Γ₁ Γ₂ Γ' : PlaneWeb}

/-- The colourings of two foams that agree on the web between them. -/
abbrev ColouringPair (N : ℕ) (W : FoamBetween Γ Γ₁) (W' : FoamBetween Γ₁ Γ') : Type :=
  {p : Colouring N W.toFoam × Colouring N W'.toFoam //
    W.topPigments p.1 = W'.bottomPigments p.2}

/-- The closed stack of a pair with a filling below and one above, coloured. -/
noncomputable def fillPair {W : FoamBetween Γ Γ₁} {W' : FoamBetween Γ₁ Γ'}
    (p : ColouringPair N W W') (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ' PlaneWeb.empty) (x : Colouring N F.toFoam) (z : Colouring N G.toFoam)
    (hx : F.topPigments x = W.bottomPigments p.1.1)
    (hz : W'.topPigments p.1.2 = G.bottomPigments z) :
    Colouring N (((F.stack W).stack W').stack G).toFoam :=
  ((F.stack W).stack W').glueColouring G
    ((F.stack W).glueColouring W' (F.glueColouring W x p.1.1 hx) p.1.2
      (by rw [topPigments_stack, (restrict_glueColouring F W x _ hx).2, p.2]))
    z (by rw [topPigments_stack, (restrict_glueColouring (F.stack W) W' _ _ _).2, hz])

/-- The weight of a filled pair. -/
theorem colourWeight_fillPair {W : FoamBetween Γ Γ₁} {W' : FoamBetween Γ₁ Γ'}
    (p : ColouringPair N W W') (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ' PlaneWeb.empty) (x : Colouring N F.toFoam) (z : Colouring N G.toFoam)
    (hx : F.topPigments x = W.bottomPigments p.1.1)
    (hz : W'.topPigments p.1.2 = G.bottomPigments z) :
    (fillPair p F G x z hx hz).colourWeight =
      lowerWeight F x * (transferWeight W p.1.1 * transferWeight W' p.1.2) *
        upperWeight G z := by
  unfold fillPair
  rw [colourWeight_stack, (restrict_glueColouring ((F.stack W).stack W') G _ _ _).1,
    (restrict_glueColouring ((F.stack W).stack W') G _ _ _).2, lowerWeight_stack,
    (restrict_glueColouring (F.stack W) W' _ _ _).1,
    (restrict_glueColouring (F.stack W) W' _ _ _).2, lowerWeight_stack,
    (restrict_glueColouring F W _ _ _).1, (restrict_glueColouring F W _ _ _).2]
  ring

/-- Pairs with equal ends whose filled stacks have weights in a constant ratio have products of
transfer weights in that ratio. -/
theorem transferWeight_pair_eq {W : FoamBetween Γ Γ₁} {W' : FoamBetween Γ₁ Γ'}
    {V : FoamBetween Γ Γ₂} {V' : FoamBetween Γ₂ Γ'} (p : ColouringPair N W W')
    (q : ColouringPair N V V') (s : FractionRing (MvPolynomial (Fin N) ℤ))
    (hb : V.bottomPigments q.1.1 = W.bottomPigments p.1.1)
    (ht : V'.topPigments q.1.2 = W'.topPigments p.1.2)
    (hw : ∀ F G x z hx hz hx' hz', (fillPair p F G x z hx hz).colourWeight =
      s * (fillPair q F G x z hx' hz').colourWeight) :
    transferWeight W p.1.1 * transferWeight W' p.1.2 =
      s * (transferWeight V q.1.1 * transferWeight V' q.1.2) := by
  classical
  by_cases hbf : IsFillable (W.bottomPigments p.1.1)
  · by_cases htf : IsFillable (W'.topPigments p.1.2)
    · obtain ⟨F, G₀, c₀, e₀⟩ := id hbf
      obtain ⟨F₁, G, c₁, e₁⟩ := id htf
      have hz : W'.topPigments p.1.2 = G.bottomPigments (F₁.upperColouring G c₁) :=
        e₁.symm.trans (F₁.topPigments_lowerColouring G c₁)
      have k := hw F G (F.lowerColouring G₀ c₀) (F₁.upperColouring G c₁) e₀ hz
        (e₀.trans hb.symm) (ht.trans hz)
      rw [colourWeight_fillPair, colourWeight_fillPair] at k
      have nx := (lowerWeight_ne_zero_iff F (F.lowerColouring G₀ c₀)).2 (e₀.symm ▸ hbf)
      have nz := (upperWeight_ne_zero_iff G (F₁.upperColouring G c₁)).2 (hz ▸ htf)
      refine mul_left_cancel₀ nx (mul_right_cancel₀ nz ?_)
      linear_combination k
    · have key : ∀ {Δ : PlaneWeb} (U : FoamBetween Δ Γ') (y : Colouring N U.toFoam),
          U.topPigments y = W'.topPigments p.1.2 → transferWeight U y = 0 := by
        intro Δ U y e
        unfold transferWeight
        rw [dif_neg (e ▸ htf)]
      rw [key W' p.1.2 rfl, key V' q.1.2 ht, mul_zero, mul_zero, mul_zero]
  · have key : ∀ {Δ : PlaneWeb} (U : FoamBetween Γ Δ) (y : Colouring N U.toFoam),
        U.bottomPigments y = W.bottomPigments p.1.1 → transferWeight U y = 0 := by
      intro Δ U y e
      unfold transferWeight
      split_ifs with hy
      · refine div_eq_zero_iff.2 (Or.inl (not_not.1 fun hne => hbf ?_))
        have := (upperWeight_ne_zero_iff _ _).1 hne
        rw [bottomPigments_stack, (restrict_glueColouring U _ _ _ _).1, e] at this
        exact this
      · rfl
    rw [key W p.1.1 rfl, key V q.1.1 hb, zero_mul, zero_mul, mul_zero]

open Classical in
/-- An entry of a product of colour matrices is a sum over pairs. -/
theorem colourMatrix_mul_apply (W : FoamBetween Γ Γ₁) (W' : FoamBetween Γ₁ Γ')
    (γ : Fin Γ.numEdges → Finset (Fin N)) (γ' : Fin Γ'.numEdges → Finset (Fin N)) :
    (colourMatrix N W * colourMatrix N W') γ γ' =
      ∑ p ∈ (Finset.univ : Finset (ColouringPair N W W')).filter (fun p =>
        W.bottomPigments p.1.1 = γ ∧ W'.topPigments p.1.2 = γ'),
        (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
            (W.numerator p.1.1) * transferWeight W p.1.1) *
          (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
            (W'.numerator p.1.2) * transferWeight W' p.1.2) := by
  rw [Finset.sum_filter, ← (W.stackColouringEquiv W').sum_comp]
  refine Eq.trans ?_ (W.sum_stack_colouring W' fun y y' =>
    if W.bottomPigments y = γ ∧ W'.topPigments y' = γ' then
      (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
          (W.numerator y) * transferWeight W y) *
        (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
          (W'.numerator y') * transferWeight W' y')
    else 0).symm
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun γ₁ _ => ?_
  unfold colourMatrix
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h₁ : W.bottomPigments y = γ <;> by_cases h₂ : W.topPigments y = γ₁ <;> simp [h₁, h₂]
  refine Finset.sum_congr rfl fun y' _ => ?_
  by_cases h₃ : W'.bottomPigments y' = γ₁ <;> by_cases h₄ : W'.topPigments y' = γ' <;> simp [h₃, h₄]

/-- Two products of colour matrices of foams without decorations agree if their pairs correspond
with equal weights of all filled stacks. -/
theorem colourMatrix_mul_eq {W : FoamBetween Γ Γ₁} {W' : FoamBetween Γ₁ Γ'}
    {V : FoamBetween Γ Γ₂} {V' : FoamBetween Γ₂ Γ'}
    (hnW : ∀ y : Colouring N W.toFoam, W.numerator y = 1)
    (hnW' : ∀ y : Colouring N W'.toFoam, W'.numerator y = 1)
    (hnV : ∀ y : Colouring N V.toFoam, V.numerator y = 1)
    (hnV' : ∀ y : Colouring N V'.toFoam, V'.numerator y = 1)
    (σ : ColouringPair N W W' ≃ ColouringPair N V V')
    (hb : ∀ p, V.bottomPigments (σ p).1.1 = W.bottomPigments p.1.1)
    (ht : ∀ p, V'.topPigments (σ p).1.2 = W'.topPigments p.1.2)
    (hw : ∀ p F G x z hx hz hx' hz', (fillPair p F G x z hx hz).colourWeight =
      (fillPair (σ p) F G x z hx' hz').colourWeight) :
    colourMatrix N W * colourMatrix N W' = colourMatrix N V * colourMatrix N V' := by
  classical
  funext γ γ'
  rw [colourMatrix_mul_apply, colourMatrix_mul_apply]
  refine Finset.sum_equiv σ (fun p => by simp [hb p, ht p]) fun p _ => ?_
  simp only [hnW, hnW', hnV, hnV', map_one, one_mul]
  have := transferWeight_pair_eq p (σ p) 1 (hb p) (ht p) fun F G x z hx hz hx' hz' => by
    rw [one_mul]; exact hw p F G x z hx hz hx' hz'
  rwa [one_mul] at this

end FoamBetween

namespace StateSpace

variable {N : ℕ} {k : Type} [CommRing k] {Γ Γ₁ Γ₂ Γ' : PlaneWeb}

/-- Linear maps of a state space agree if they agree on the classes of foams. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module (SymPoly N k) M]
    {f g : StateSpace N k Γ →ₗ[SymPoly N k] M}
    (h : ∀ F, f (foamClass N k F) = g (foamClass N k F)) : f = g := by
  apply Submodule.linearMap_qext
  apply Finsupp.lhom_ext
  intro F a
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
  rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, map_smul, map_smul]
  exact congrArg (a • ·) (h F)

/-- Two foams into a web with the same colour vector have the same class. -/
theorem foamClass_eq_of_colourVector {F F' : FoamBetween PlaneWeb.empty Γ}
    (h : FoamBetween.colourVector N F = FoamBetween.colourVector N F') :
    foamClass N k F = foamClass N k F' := by
  have hpv : ∀ G : FoamBetween Γ PlaneWeb.empty, (F.stack G).toDecoratedFoam.polynomialValue N k =
      (F'.stack G).toDecoratedFoam.polynomialValue N k := fun G => by
    have e : (F.stack G).toDecoratedFoam.integralValue N =
        (F'.stack G).toDecoratedFoam.integralValue N := by
      refine DecoratedFoam.integralValue_eq _ N (FoamBetween.isClosed_stack F G) _ ?_
      rw [DecoratedFoam.algebraMap_integralValue _ N (FoamBetween.isClosed_stack F' G),
        FoamBetween.evaluation_stack_eq_sum, FoamBetween.evaluation_stack_eq_sum, h]
    exact Subtype.ext (congrArg (MvPolynomial.map (Int.castRingHom k)) (congrArg Subtype.val e))
  rw [foamClass, foamClass, Submodule.Quotient.eq, LinearMap.mem_ker]
  refine Finsupp.lhom_ext fun G b => ?_
  simp [foamPairing, hpv G]

/-- A foam with the colour vector zero has the class zero. -/
theorem foamClass_eq_zero_of_colourVector {F : FoamBetween PlaneWeb.empty Γ}
    (h : FoamBetween.colourVector N F = 0) : foamClass N k F = 0 := by
  rw [foamClass, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  refine Finsupp.lhom_ext fun G b => ?_
  have e : (F.stack G).toDecoratedFoam.integralValue N = 0 :=
    DecoratedFoam.integralValue_eq _ N (FoamBetween.isClosed_stack F G) 0 (by
      rw [ZeroMemClass.coe_zero, map_zero, FoamBetween.evaluation_stack_eq_sum, h]
      simp)
  have e' : (F.stack G).toDecoratedFoam.polynomialValue N k = 0 := Subtype.ext (by
    show MvPolynomial.map (Int.castRingHom k) _ = 0
    rw [e, ZeroMemClass.coe_zero, map_zero])
  simp [foamPairing, e']

/-- Two composites of foam maps agree if the products of colour matrices do. -/
theorem foamMap_comp_eq_of_colourMatrix (W : FoamBetween Γ Γ₁) (W' : FoamBetween Γ₁ Γ')
    (V : FoamBetween Γ Γ₂) (V' : FoamBetween Γ₂ Γ')
    (h : FoamBetween.colourMatrix N W * FoamBetween.colourMatrix N W' =
      FoamBetween.colourMatrix N V * FoamBetween.colourMatrix N V') :
    (foamMap N k W').comp (foamMap N k W) = (foamMap N k V').comp (foamMap N k V) := by
  refine linearMap_ext fun F => ?_
  simp only [LinearMap.comp_apply, foamMap_foamClass]
  refine foamClass_eq_of_colourVector ?_
  rw [FoamBetween.colourVector_stack, FoamBetween.colourVector_stack,
    FoamBetween.colourVector_stack, FoamBetween.colourVector_stack, Matrix.vecMul_vecMul,
    Matrix.vecMul_vecMul, h]

/-- The map of a foam whose colour matrix vanishes is zero. -/
theorem foamMap_eq_zero_of_colourMatrix (W : FoamBetween Γ Γ')
    (h : FoamBetween.colourMatrix N W = 0) : foamMap N k W = 0 := by
  refine linearMap_ext fun F => ?_
  simp only [foamMap_foamClass, LinearMap.zero_apply]
  refine foamClass_eq_zero_of_colourVector ?_
  rw [FoamBetween.colourVector_stack, h, Matrix.vecMul_zero]

end StateSpace

end GlFoam
