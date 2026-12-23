/-
Subdivisions of webs act on the state spaces by invertible maps that commute with membranes.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SubdivisionMapsMembrane
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackDegreeDecorated
import Canon.LinkPoly.FoamEvaluation.StateSpace

/-!
# Subdivisions and state spaces

The straight foam of a subdivision gives an isomorphism of state spaces of degree zero: there and
back is, on every colouring that can be filled, a sign, so twice there and back is the identity.
Membrane foams of two webs and of their subdivisions round one quadrilateral commute with these
isomorphisms.

* `GlFoam.CarriesColourings.foamMap_back_sq`: twice there and back.
* `GlFoam.IsSubdivision.stateSpaceEquiv`, `GlFoam.IsSubdivision.stateSpaceEquiv_mem_part_iff`:
  the isomorphism.
* `GlFoam.IsSubdivision.foamMap_membrane_comm`: it commutes with membranes.
-/

namespace GlFoam

open FoamBetween StateSpace

variable {N : ℕ} {k : Type} [CommRing k] {Γ Γ' : PlaneWeb}

namespace CarriesColourings

variable {W : FoamBetween Γ Γ'} {W' : FoamBetween Γ' Γ}
  {φ : (Fin Γ.numEdges → Finset (Fin N)) → Fin Γ'.numEdges → Finset (Fin N)}
  {ψ : (Fin Γ'.numEdges → Finset (Fin N)) → Fin Γ.numEdges → Finset (Fin N)}

/-- The square weights of the colourings of a foam that carries colourings are one. -/
theorem squareWeight_eq_one (hW : CarriesColourings W φ) (c : Colouring N W.toFoam) :
    c.squareWeight = 1 :=
  Finset.prod_eq_one fun p _ => by simp [hW.eulerChar_eq_zero]

/-- The entry of the colour matrix on the graph. -/
theorem colourMatrix_bottom (hW : CarriesColourings W φ) (c : Colouring N W.toFoam) :
    colourMatrix N W (W.bottomPigments c) (φ (W.bottomPigments c)) =
      transferWeight W c := by
  classical
  have hs : Finset.univ.filter (fun d : Colouring N W.toFoam =>
      W.bottomPigments d = W.bottomPigments c ∧ W.topPigments d = φ (W.bottomPigments c)) = {c} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨by simp [hW.top_eq],
      fun d hd => hW.eq_of_bottom d c (Finset.mem_filter.1 hd).2.1⟩
  have hn : W.numerator c = 1 := by
    simp [DecoratedFoam.numerator, hW.decoration_eq_one]
  simp only [colourMatrix, hs, Finset.sum_singleton, hn, map_one, one_mul]

open Classical in
/-- There and back is a sign on every colouring that can be filled. -/
theorem exists_sign (hW : CarriesColourings W φ) (hW' : CarriesColourings W' ψ)
    (hinv : ∀ γ, Γ.IsColouring γ → ψ (φ γ) = γ) {γ : Fin Γ.numEdges → Finset (Fin N)}
    (hγ : IsFillable γ) :
    ∃ e : FractionRing (MvPolynomial (Fin N) ℤ), e * e = 1 ∧
      ∀ g, (colourMatrix N W * colourMatrix N W') γ g = if g = γ then e else 0 := by
  have hfill := hW.isFillable hW' hγ (hinv γ hγ.isColouring)
  obtain ⟨c, rfl⟩ := hW.exists_bottom γ hγ.isColouring
  obtain ⟨c', hc'⟩ := hW'.exists_bottom _ hfill.isColouring
  have hrow : ∀ g, (colourMatrix N W * colourMatrix N W') (W.bottomPigments c) g =
      transferWeight W c * colourMatrix N W' (W'.bottomPigments c') g := fun g => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (φ (W.bottomPigments c))
      (fun m _ hm => by rw [hW.colourMatrix_eq_zero hm, zero_mul]) (by simp),
      hW.colourMatrix_bottom, hc']
  have hback : ψ (W'.bottomPigments c') = W.bottomPigments c := by
    rw [hc', hinv _ hγ.isColouring]
  refine ⟨transferWeight W c * transferWeight W' c', ?_, fun g => ?_⟩
  · have k₁ := transferWeight_sq W c hγ
    have k₂ := transferWeight_sq W' c' (hc' ▸ hfill)
    rw [hW.squareWeight_eq_one, one_mul, hW.top_eq] at k₁
    rw [hW'.squareWeight_eq_one, one_mul, hW'.top_eq, hback, hc', ← k₁] at k₂
    refine mul_right_cancel₀ ((webSquare_ne_zero_iff _).2 hγ) ?_
    linear_combination k₂
  · rw [hrow]
    split_ifs with hg
    · rw [hg, ← hback, hW'.colourMatrix_bottom]
    · rw [hW'.colourMatrix_eq_zero (fun e => hg (e.trans hback)), mul_zero]

/-- **Twice there and back.**  If two foams carry the colourings there and back, the map of going
there and back twice is the identity. -/
theorem foamMap_back_sq (hW : CarriesColourings W φ) (hW' : CarriesColourings W' ψ)
    (hinv : ∀ γ, Γ.IsColouring γ → ψ (φ γ) = γ) (x : StateSpace N k Γ) :
    foamMap N k W' (foamMap N k W (foamMap N k W' (foamMap N k W x))) = x := by
  classical
  suffices (((foamMap N k W').comp (foamMap N k W)).comp (foamMap N k W')).comp (foamMap N k W) =
      LinearMap.id from LinearMap.congr_fun this x
  refine linearMap_ext fun F => ?_
  simp only [LinearMap.comp_apply, foamMap_foamClass, LinearMap.id_apply]
  refine foamClass_eq_of_colourVector (funext fun g => ?_)
  rw [colourVector_stack, colourVector_stack, colourVector_stack, colourVector_stack,
    Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
    Matrix.vecMul, dotProduct, Finset.sum_eq_single g]
  · by_cases hg : IsFillable g
    · obtain ⟨e, he, hrow⟩ := hW.exists_sign hW' hinv hg
      rw [Matrix.mul_apply, Finset.sum_eq_single g
        (fun m _ hm => by rw [hrow, if_neg hm, zero_mul]) (by simp), hrow, if_pos rfl, he, mul_one]
    · rw [colourVector_eq_zero F hg, zero_mul]
  · intro γ _ hne
    by_cases hγ : IsFillable γ
    · obtain ⟨e, -, hrow⟩ := hW.exists_sign hW' hinv hγ
      rw [Matrix.mul_apply, Finset.sum_eq_single γ
        (fun m _ hm => by rw [hrow, if_neg hm, zero_mul]) (by simp), hrow g,
        if_neg (Ne.symm hne), mul_zero, mul_zero]
    · rw [colourVector_eq_zero F hγ, zero_mul]
  · simp

/-- Without colourings that can be filled the state space is zero. -/
theorem eq_zero_of_not_fillable (hΓ : ∀ γ : Fin Γ.numEdges → Finset (Fin N), ¬ IsFillable γ)
    (x : StateSpace N k Γ) : x = 0 := by
  have h0 : (LinearMap.id : StateSpace N k Γ →ₗ[SymPoly N k] StateSpace N k Γ) = 0 :=
    linearMap_ext fun F => by
      simpa using foamClass_eq_zero_of_colourVector
        (funext fun γ => colourVector_eq_zero F (hΓ γ))
  exact LinearMap.congr_fun h0 x

end CarriesColourings

namespace IsSubdivision

variable {parent : Fin Γ'.numEdges → Fin Γ.numEdges} (h : IsSubdivision Γ Γ' parent)

/-- The isomorphism of state spaces of a subdivision: the map of its straight foam. -/
noncomputable def stateSpaceEquiv :
    StateSpace N k Γ ≃ₗ[SymPoly N k] StateSpace N k Γ' :=
  { foamMap N k h.downFoam with
    invFun := fun x => foamMap N k h.upFoam (foamMap N k h.downFoam (foamMap N k h.upFoam x))
    left_inv := fun x => h.carriesColourings_down.foamMap_back_sq h.carriesColourings_up
      (fun γ _ => h.pushforward_pullback γ) x
    right_inv := fun x => h.carriesColourings_up.foamMap_back_sq h.carriesColourings_down
      (fun _ hγ => h.pullback_pushforward hγ) x }

/-- The isomorphism is the map of the straight foam. -/
theorem stateSpaceEquiv_toLinearMap :
    (h.stateSpaceEquiv (N := N) (k := k)).toLinearMap = foamMap N k h.downFoam := rfl

/-- The isomorphism keeps the degrees. -/
theorem stateSpaceEquiv_mem_part_iff (x : StateSpace N k Γ) (j : ℤ) :
    h.stateSpaceEquiv (N := N) (k := k) x ∈ part N k Γ' j ↔ x ∈ part N k Γ j := by
  by_cases hf : ∃ γ : Fin Γ.numEdges → Finset (Fin N), IsFillable γ
  · obtain ⟨γ, hγ⟩ := hf
    have hT := h.carriesColourings_down (N := N)
    have hU := h.carriesColourings_up (N := N)
    have hγ' := hT.isFillable hU hγ (h.pushforward_pullback γ)
    have dT := hT.degree_eq_zero hγ hγ'
    have dU := hU.degree_eq_zero hγ' ((h.pushforward_pullback γ).symm ▸ hγ)
    constructor
    · intro hx
      have step : ∀ {Δ Δ' : PlaneWeb} (W : FoamBetween Δ Δ'), W.toDecoratedFoam.IsHomogeneous →
          W.toDecoratedFoam.degree N = 0 → ∀ {y : StateSpace N k Δ}, y ∈ part N k Δ j →
          foamMap N k W y ∈ part N k Δ' j := fun W hW hd y hy => by
        have := foamMap_mem_part N k W hW hy
        rwa [hd, add_zero] at this
      rw [← (h.stateSpaceEquiv (N := N) (k := k)).symm_apply_apply x]
      exact step _ hU.isHomogeneous dU (step _ hT.isHomogeneous dT (step _ hU.isHomogeneous dU hx))
    · intro hx
      have := foamMap_mem_part N k h.downFoam hT.isHomogeneous hx
      rwa [dT, add_zero] at this
  · have h0 := CarriesColourings.eq_zero_of_not_fillable (k := k) (not_exists.1 hf) x
    simp [h0]

/-- **Subdivisions commute with membranes.**  The isomorphisms of subdivisions of two webs commute
with the maps of membranes round one quadrilateral, if the segments of the webs on it do not all
run one way round it. -/
theorem foamMap_membrane_comm {Γ₁ Γ₁' : PlaneWeb}
    {parent₁ : Fin Γ₁'.numEdges → Fin Γ₁.numEdges} (h₁ : IsSubdivision Γ₁ Γ₁' parent₁)
    {P : Fin 4 → ℝ × ℝ} (hs : IsSquareStep Γ Γ₁ P) (hs' : IsSquareStep Γ' Γ₁' P)
    (halong : ∃ k x, unionTail Γ Γ₁ x = P k ∧ unionHead Γ Γ₁ x = P (k + 1))
    (hagainst : ∃ k x, unionTail Γ Γ₁ x = P (k + 1) ∧ unionHead Γ Γ₁ x = P k) :
    (foamMap N k (membrane hs')).comp (h.stateSpaceEquiv (N := N) (k := k)).toLinearMap =
      (h₁.stateSpaceEquiv (N := N) (k := k)).toLinearMap.comp (foamMap N k (membrane hs)) := by
  rw [stateSpaceEquiv_toLinearMap, stateSpaceEquiv_toLinearMap]
  obtain ⟨lift, hlift⟩ := h.exists_membraneLift (N := N) h₁ hs hs'
  exact foamMap_comp_eq_of_colourMatrix _ _ _ _ (h.colourMatrix_downFoam_membrane h₁ hs hs' lift
    (fun y => (hlift y).1) (fun y => (hlift y).2.1)
    (fun y => h.membraneLift_circleEdge_iff h₁ (hlift y).1 (hlift y).2.1 (hlift y).2.2)
    (exists_quadSide_no_circle hs halong hagainst)
    fun y S _ => h.eulerChar_membraneLift h₁ (hlift y).1 (hlift y).2.1 (hlift y).2.2 S)

end IsSubdivision

end GlFoam
