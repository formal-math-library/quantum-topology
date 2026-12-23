/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.BottElement
import Canon.Lemmas.KTheory.Banach.Functorial

/-!
# Multiplication by the Bott element

For an action on a normed algebra `R` with unit, the classes over `R` are multiplied by the Bott
element of the line of a character to classes over the functions on the compactified line with
values in `R`.  The index on the projective line takes the product back to the class multiplied
by minus a power of the character, so the multiplication is injective.  When a product with the
Bott element in a second variable is unchanged by the exchange of the two variables, the index
shows that a power of the character moves it into the image of the multiplication.

## Main results

* `KTheory.bottMul`: the multiplication.
* `KTheory.map_bottMul`, `KTheory.map_infty_bottMul`: naturality and the value at infinity.
* `KTheory.lineIndex_bottMul`, `KTheory.bottMul_injective`: its index and injectivity.
* `KTheory.exists_bottMul_eq_of_exchange`: the rotation argument.
-/

open Filter Matrix Topology
open scoped OnePoint

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* Circle)

section General

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (σ : G →* (R →ₐ[ℂ] R))
  (hσ : ∀ g, Continuous (σ g))

/-- The action on the functions with values in `R` on the compactified line. -/
noncomputable abbrev lineValuesAction :
    G →* (C(OnePoint (WeightLine χ), R) →ₐ[ℂ] C(OnePoint (WeightLine χ), R)) :=
  onePointAction (WeightLine χ) σ hσ

/-- The functions with scalar values as functions with values in `R`. -/
noncomputable def scalarFun (R : Type*) [NormedRing R] [NormedAlgebra ℂ R] (X : Type*)
    [TopologicalSpace X] : C(OnePoint X, ℂ) →ₐ[ℂ] C(OnePoint X, R) :=
  (Algebra.ofId ℂ R).compLeftContinuous ℂ (continuous_algebraMap ℂ R)

/-- The values of a function with scalar values. -/
@[simp]
theorem scalarFun_apply {X : Type*} [TopologicalSpace X] (F : C(OnePoint X, ℂ))
    (z : OnePoint X) : scalarFun R X F z = algebraMap ℂ R (F z) := rfl

/-- Functions with scalar values commute with constants. -/
theorem isCommutingPair_line :
    IsCommutingPair (lineFunctionAction χ) σ (lineValuesAction χ σ hσ)
      (scalarFun R (WeightLine χ)) (constAlgHom (X := WeightLine χ)) where
  commute _ _ := ContinuousMap.ext fun _ => Algebra.commutes _ _
  equivariant_left g _ := ContinuousMap.ext fun _ => ((σ g).commutes _).symm
  equivariant_right g r := const_onePointAction σ hσ g r

/-- Constants commute with functions with scalar values. -/
theorem isCommutingPair_line_symm :
    IsCommutingPair σ (lineFunctionAction χ) (lineValuesAction χ σ hσ)
      (constAlgHom (X := WeightLine χ)) (scalarFun R (WeightLine χ)) where
  commute a b := ((isCommutingPair_line χ σ hσ).commute b a).symm
  equivariant_left := (isCommutingPair_line χ σ hσ).equivariant_right
  equivariant_right := (isCommutingPair_line χ σ hσ).equivariant_left

/-- **Multiplication by the Bott element.** -/
noncomputable def bottMul : equivariantK0 σ →+ equivariantK0 (lineValuesAction χ σ hσ) :=
  k0Product (isCommutingPair_line χ σ hσ) (bottElement χ)

/-- Multiplication by the Bott element from the other side. -/
theorem bottMul_eq_k0Product (r : equivariantK0 σ) :
    bottMul χ σ hσ r = k0Product (isCommutingPair_line_symm χ σ hσ) r (bottElement χ) :=
  k0Product_comm (isCommutingPair_line_symm χ σ hσ) (isCommutingPair_line χ σ hσ) r _

/-- The value at infinity takes a product with the Bott element to zero. -/
theorem map_infty_bottMul
    (h : ∀ g F, (constAlgHom (X := WeightLine χ)).comp (evalHom (∞ : OnePoint (WeightLine χ)))
        (lineValuesAction χ σ hσ g F) = lineValuesAction χ σ hσ g
      ((constAlgHom (X := WeightLine χ)).comp (evalHom (∞ : OnePoint (WeightLine χ))) F))
    (r : equivariantK0 σ) :
    equivariantK0.map
      ((constAlgHom (X := WeightLine χ)).comp (evalHom (∞ : OnePoint (WeightLine χ)))) h
      (bottMul χ σ hσ r) = 0 := by
  have h₀ : IsCommutingPair (lineFunctionAction χ) σ (lineValuesAction χ σ hσ)
      ((scalarFun R (WeightLine χ)).comp (lineInfty χ))
      ((constAlgHom (X := WeightLine χ)).comp (AlgHom.id ℂ R)) :=
    ⟨fun a b => (isCommutingPair_line χ σ hσ).commute (lineInfty χ a) b,
      fun g a => (congrArg (scalarFun R (WeightLine χ)) (lineInfty_equivariant χ g a)).trans
        ((isCommutingPair_line χ σ hσ).equivariant_left g (lineInfty χ a)),
      (isCommutingPair_line χ σ hσ).equivariant_right⟩
  have h₁ : IsCommutingPair (lineFunctionAction χ) σ (lineValuesAction χ σ hσ)
      (((constAlgHom (X := WeightLine χ)).comp (evalHom (∞ : OnePoint (WeightLine χ)))).comp
        (scalarFun R (WeightLine χ)))
      (((constAlgHom (X := WeightLine χ)).comp (evalHom (∞ : OnePoint (WeightLine χ)))).comp
        (constAlgHom (X := WeightLine χ))) :=
    ⟨fun a b => ((isCommutingPair_line χ σ hσ).commute a b).map
        ((constAlgHom (X := WeightLine χ)).comp (evalHom (∞ : OnePoint (WeightLine χ)))),
      fun g a => (congrArg _ ((isCommutingPair_line χ σ hσ).equivariant_left g a)).trans (h g _),
      fun g b => (congrArg _ ((isCommutingPair_line χ σ hσ).equivariant_right g b)).trans (h g _)⟩
  have hs : ((constAlgHom (X := WeightLine χ)).comp (evalHom (∞ : OnePoint (WeightLine χ)))).comp
      (scalarFun R (WeightLine χ)) = (scalarFun R (WeightLine χ)).comp (lineInfty χ) :=
    AlgHom.ext fun _ => ContinuousMap.ext fun _ => rfl
  have hc : ((constAlgHom (X := WeightLine χ)).comp (evalHom (∞ : OnePoint (WeightLine χ)))).comp
      (constAlgHom (X := WeightLine χ)) =
        (constAlgHom (X := WeightLine χ)).comp (AlgHom.id ℂ R) :=
    AlgHom.ext fun _ => ContinuousMap.ext fun _ => rfl
  rw [bottMul, map_k0Product (isCommutingPair_line χ σ hσ) _ h h₁, k0Product_congr hs hc h₁ h₀,
    ← k0Product_map (isCommutingPair_line χ σ hσ) (lineInfty χ) (lineInfty_equivariant χ)
      (AlgHom.id ℂ R) (fun _ _ => rfl) h₀, map_lineInfty_bottElement, map_zero]
  rfl

/-- Multiplication by the Bott element commutes with scalar classes. -/
theorem k0Product_scalars_bottMul (c : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)))
    (r : equivariantK0 σ) :
    k0Product (isCommutingPair_scalars (lineValuesAction χ σ hσ)) c (bottMul χ σ hσ r) =
      bottMul χ σ hσ (k0Product (isCommutingPair_scalars σ) c r) :=
  k0Product_scalars_left (isCommutingPair_line χ σ hσ) _ _ c (bottElement χ) r

variable {R' : Type*} [NormedRing R'] [NormedAlgebra ℂ R'] (σ' : G →* (R' →ₐ[ℂ] R'))
  (hσ' : ∀ g, Continuous (σ' g))

/-- Multiplication by the Bott element is natural. -/
theorem map_bottMul (φ : R →ₐ[ℂ] R') (hφc : Continuous φ) (hφ : ∀ g r, φ (σ g r) = σ' g (φ r))
    (r : equivariantK0 σ) :
    equivariantK0.map (φ.compLeftContinuous ℂ hφc) (compLeft_onePointAction φ hφc hφ)
        (bottMul χ σ hσ r) =
      bottMul χ σ' hσ' (equivariantK0.map φ hφ r) := by
  have h := isCommutingPair_line χ σ hσ
  have h' := isCommutingPair_line χ σ' hσ'
  have hs : (φ.compLeftContinuous ℂ hφc).comp (scalarFun R (WeightLine χ)) =
      (scalarFun R' (WeightLine χ)).comp (AlgHom.id ℂ _) :=
    AlgHom.ext fun F => ContinuousMap.ext fun z => φ.commutes _
  have hc : (φ.compLeftContinuous ℂ hφc).comp (constAlgHom (X := WeightLine χ)) =
      (constAlgHom (X := WeightLine χ)).comp φ :=
    AlgHom.ext fun r => ContinuousMap.ext fun z => rfl
  have h₁ : IsCommutingPair (lineFunctionAction χ) σ (lineValuesAction χ σ' hσ')
      ((φ.compLeftContinuous ℂ hφc).comp (scalarFun R (WeightLine χ)))
      ((φ.compLeftContinuous ℂ hφc).comp (constAlgHom (X := WeightLine χ))) :=
    ⟨fun a b => (h.commute a b).map (φ.compLeftContinuous ℂ hφc),
      fun g a => (congrArg _ (h.equivariant_left g a)).trans (compLeft_onePointAction φ hφc hφ g _),
      fun g b =>
        (congrArg _ (h.equivariant_right g b)).trans (compLeft_onePointAction φ hφc hφ g _)⟩
  have h₂ : IsCommutingPair (lineFunctionAction χ) σ (lineValuesAction χ σ' hσ')
      ((scalarFun R' (WeightLine χ)).comp (AlgHom.id ℂ _))
      ((constAlgHom (X := WeightLine χ)).comp φ) := by
    rw [← hs, ← hc]
    exact h₁
  have hid : ∀ g F, AlgHom.id ℂ C(OnePoint (WeightLine χ), ℂ) (lineFunctionAction χ g F) =
      lineFunctionAction χ g (AlgHom.id ℂ C(OnePoint (WeightLine χ), ℂ) F) := fun _ _ => rfl
  rw [bottMul, bottMul, map_k0Product h _ _ h₁, k0Product_congr hs hc h₁ h₂,
    ← k0Product_map h' (AlgHom.id ℂ _) hid φ hφ h₂,
    k0_map_id (σ := lineFunctionAction χ)]

end General

section Index

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
  (σ : G →* (R →ₐ[ℂ] R)) (hσ : ∀ g, Continuous (σ g))

/-- The index of a product with the Bott element is minus the product with a power of the
character. -/
theorem lineIndex_bottMul (r : equivariantK0 σ) :
    lineIndex (lineData_sphereToLine χ σ hσ) χ.continuous (bottMul χ σ hσ r) =
      ((fun M => -k0Product (isCommutingPair_scalars σ)
          (powersClass (χ := χ.toMonoidHom) χ.continuous fun _ : Fin 1 => 2 * M + 1) r :
          ℕ → equivariantK0 σ) : Germ atTop (equivariantK0 σ)) := by
  let twist : equivariantK0 σ →+ Germ (atTop : Filter ℕ) (equivariantK0 σ) :=
    (Germ.coeAddHom atTop).comp (-AddMonoidHom.pi fun M =>
      k0Product (isCommutingPair_scalars σ)
        (powersClass (χ := χ.toMonoidHom) χ.continuous fun _ : Fin 1 => 2 * M + 1))
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (lineIndex (lineData_sphereToLine χ σ hσ) χ.continuous).comp (bottMul χ σ hσ))
    (ψ := twist) fun P => ?_) r
  have hP : Intertwines σ P.rep P.rep P.matrix := P.equivariant
  rw [show equivariantK0.of P = idemClass σ P.rep P.continuous_rep P.matrix P.isIdempotentElem hP
    from (idemClass_matrix P).symm, AddMonoidHom.comp_apply, bottMul, bottElement, map_sub,
    AddMonoidHom.sub_apply, k0Product_idemClass, k0Product_idemClass,
    lineIndex_bott_mul (lineData_sphereToLine χ σ hσ) χ.continuous P.continuous_rep
      P.isIdempotentElem hP
      (isIdempotentElem_tensorMatrix (isCommutingPair_line χ σ hσ)
        (isIdempotentElem_bottProjection χ) P.isIdempotentElem) _ (fun p q ξ => ?_)
      (isIdempotentElem_tensorMatrix (isCommutingPair_line χ σ hσ)
        IsIdempotentElem.one P.isIdempotentElem) _ (fun p q ξ => ?_)]
  · rfl
  · simp [bottProjection_sphereToLine]
  · obtain ⟨i, a⟩ := p
    obtain ⟨j, b⟩ := q
    obtain rfl := Subsingleton.elim i j
    simp

/-- Multiplication by the Bott element is injective. -/
theorem bottMul_injective : Function.Injective (bottMul χ σ hσ) := by
  refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
  have h := lineIndex_bottMul χ σ hσ r
  rw [hr, map_zero] at h
  obtain ⟨M, hM⟩ := (Germ.coe_eq.1 h).exists
  refine k0Product_character_injective (σ := σ) (χ := χ.toMonoidHom) χ.continuous (2 * M + 1) ?_
  rw [map_zero]
  exact neg_eq_zero.1 hM.symm

omit [CompleteSpace R] in
/-- A group element acts continuously on the functions on the compactified line. -/
theorem continuous_lineValuesAction (g : G) : Continuous (lineValuesAction χ σ hσ g) :=
  (ContinuousMap.continuous_postcomp (⟨σ g, hσ g⟩ : C(R, R))).comp
    (ContinuousMap.continuous_precomp (onePointTranslation (WeightLine χ) g⁻¹))

/-- The exchange of the variables of functions of two variables on the compactified line. -/
noncomputable def exchangeFun :
    C(OnePoint (WeightLine χ), C(OnePoint (WeightLine χ), R)) →ₐ[ℂ]
      C(OnePoint (WeightLine χ), C(OnePoint (WeightLine χ), R)) where
  toFun H := (H.uncurry.comp ⟨Prod.swap, continuous_swap⟩).curry
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

omit [CompleteSpace R] in
/-- The values of an exchanged function. -/
@[simp]
theorem exchangeFun_apply (H : C(OnePoint (WeightLine χ), C(OnePoint (WeightLine χ), R)))
    (u v : OnePoint (WeightLine χ)) : exchangeFun χ H u v = H v u := rfl

omit [CompleteSpace R] in
/-- The exchange commutes with the actions. -/
theorem exchangeFun_equivariant (g : G)
    (H : C(OnePoint (WeightLine χ), C(OnePoint (WeightLine χ), R))) :
    exchangeFun χ (lineValuesAction χ (lineValuesAction χ σ hσ)
        (continuous_lineValuesAction χ σ hσ) g H) =
      lineValuesAction χ (lineValuesAction χ σ hσ) (continuous_lineValuesAction χ σ hσ) g
        (exchangeFun χ H) :=
  ContinuousMap.ext fun _ => ContinuousMap.ext fun _ => rfl

/-- The index of a product with the Bott element, after the exchange, is the product of the
index with the Bott element. -/
theorem lineIndex_exchange_bottMul (z : equivariantK0 (lineValuesAction χ σ hσ)) :
    lineIndex (lineData_sphereToLine χ (lineValuesAction χ σ hσ)
        (continuous_lineValuesAction χ σ hσ)) χ.continuous
        (equivariantK0.map (exchangeFun χ) (exchangeFun_equivariant χ σ hσ)
          (bottMul χ (lineValuesAction χ σ hσ) (continuous_lineValuesAction χ σ hσ) z)) =
      (lineIndex (lineData_sphereToLine χ σ hσ) χ.continuous z).map (bottMul χ σ hσ) := by
  let bottHomGerm : Germ (atTop : Filter ℕ) (equivariantK0 σ) →+
      Germ (atTop : Filter ℕ) (equivariantK0 (lineValuesAction χ σ hσ)) :=
    { toFun := fun a => a.map (bottMul χ σ hσ)
      map_zero' := Germ.coe_eq.2 (Eventually.of_forall fun _ => map_zero _)
      map_add' := fun a b => Germ.inductionOn₂ a b fun _ _ =>
        Germ.coe_eq.2 (Eventually.of_forall fun _ => map_add _ _ _) }
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := ((lineIndex (lineData_sphereToLine χ (lineValuesAction χ σ hσ)
        (continuous_lineValuesAction χ σ hσ)) χ.continuous).comp
      (equivariantK0.map (exchangeFun χ) (exchangeFun_equivariant χ σ hσ))).comp
        (bottMul χ (lineValuesAction χ σ hσ) (continuous_lineValuesAction χ σ hσ)))
    (ψ := bottHomGerm.comp (lineIndex (lineData_sphereToLine χ σ hσ) χ.continuous))
      fun P => ?_) z
  have hP : Intertwines (lineValuesAction χ σ hσ) P.rep P.rep P.matrix := P.equivariant
  have D := lineData_sphereToLine χ (lineValuesAction χ σ hσ)
    (continuous_lineValuesAction χ σ hσ)
  have D' := lineData_sphereToLine χ σ hσ
  have hout := isCommutingPair_line_symm χ (lineValuesAction χ σ hσ)
    (continuous_lineValuesAction χ σ hσ)
  have hin := isCommutingPair_line_symm χ σ hσ
  rw [show equivariantK0.of P = idemClass _ P.rep P.continuous_rep P.matrix P.isIdempotentElem hP
    from (idemClass_matrix P).symm]
  simp only [AddMonoidHom.comp_apply]
  rw [bottMul_eq_k0Product, bottElement, map_sub, map_sub, map_sub, k0Product_idemClass,
    k0Product_idemClass, map_idemClass, map_idemClass, lineIndex_idemClass, lineIndex_idemClass,
    lineIndex_idemClass, ← Germ.coe_sub]
  refine Germ.coe_eq.2 ?_
  filter_upwards [eventually_quantizedClass_eq_k0Product D D' χ.continuous hin
      ContinuousMap.continuous_const' P.continuous_rep P.isIdempotentElem hP (continuous_bottRep χ)
      (isIdempotentElem_bottProjection χ) (intertwines_bottProjection χ)
      ((hP.tensor hout (intertwines_bottProjection χ)).map_algHom _
        (exchangeFun_equivariant χ σ hσ))
      (fun _ _ _ => ContinuousMap.ext fun _ => rfl),
    eventually_quantizedClass_eq_k0Product D D' χ.continuous hin
      ContinuousMap.continuous_const' P.continuous_rep P.isIdempotentElem hP (continuous_lineRep χ)
      IsIdempotentElem.one (intertwines_one (σ := lineFunctionAction χ) (ρ := ⇑(lineRep χ)))
      ((hP.tensor hout intertwines_one).map_algHom _ (exchangeFun_equivariant χ σ hσ))
      (fun p q _ => ContinuousMap.ext fun _ => by
        obtain ⟨a, i⟩ := p
        obtain ⟨b, j⟩ := q
        obtain rfl := Subsingleton.elim i j
        simp)] with M hb he
  rw [Pi.sub_apply, hb, he, ← map_sub]
  exact (bottMul_eq_k0Product χ σ hσ _).symm

/-- A class whose product with the Bott element in a second variable is unchanged by the
exchange is a product with the Bott element. -/
theorem exists_bottMul_eq_of_exchange (z : equivariantK0 (lineValuesAction χ σ hσ))
    (hz : equivariantK0.map (exchangeFun χ) (exchangeFun_equivariant χ σ hσ)
        (bottMul χ (lineValuesAction χ σ hσ) (continuous_lineValuesAction χ σ hσ) z) =
      bottMul χ (lineValuesAction χ σ hσ) (continuous_lineValuesAction χ σ hσ) z) :
    ∃ r, bottMul χ σ hσ r = z := by
  have h := lineIndex_exchange_bottMul χ σ hσ z
  rw [hz, lineIndex_bottMul] at h
  revert h
  refine Germ.inductionOn (lineIndex (lineData_sphereToLine χ σ hσ) χ.continuous z) fun y h => ?_
  obtain ⟨M, hM⟩ := (Germ.coe_eq.1 h).exists
  have hinv : Continuous (χ.toMonoidHom⁻¹ : G →* Circle) := χ.continuous.inv
  refine ⟨-k0Product (isCommutingPair_scalars σ)
    (powersClass hinv fun _ : Fin 1 => 2 * M + 1) (y M), ?_⟩
  rw [map_neg, ← k0Product_scalars_bottMul, ← (show _ = bottMul χ σ hσ (y M) from hM), map_neg,
    neg_neg]
  exact k0Product_character_leftInverse (χ := χ.toMonoidHom) χ.continuous hinv _ z

end Index

end KTheory
