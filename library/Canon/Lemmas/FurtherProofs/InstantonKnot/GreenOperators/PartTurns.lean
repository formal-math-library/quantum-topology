/-
A part of the values of operators over a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commutators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Rebased
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedValues

/-!
# Turns of a part of the values

Let the Hilbert space `H₂` be a part of the Hilbert space `H` of the values.  An isomorphism of the
part acts on `H`, and on a copy of the part beside `H`.  These two isomorphisms are joined by a
rotation of the part and its copy.

## Main definitions

* `FurtherProofs.InstantonKnot.IsGreenPart`: parts of the values.
* `FurtherProofs.InstantonKnot.partMap`: maps of the part as maps of all values.
* `FurtherProofs.InstantonKnot.partRotation`: the rotation of the part and its copy.
* `FurtherProofs.InstantonKnot.rotatedMap`: the path from the map of the copy to that of the part.
* `FurtherProofs.InstantonKnot.insertPart`: operators on the part beside operators on all values.

## Main results

* `FurtherProofs.InstantonKnot.isTurn_const_iff`: turns which do not depend on the time.
* `FurtherProofs.InstantonKnot.IsGreenPart.isTurn_partMap`,
  `FurtherProofs.InstantonKnot.IsGreenPart.isTurn_rotatedMap`: these maps are turns.
* `FurtherProofs.InstantonKnot.IsComplexFor.comp_add_eq`: turns which commute with a complex
  structure.
-/

open ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction
open FloerAnalysis (fibreMul)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H₂]
  [InnerProductSpace ℝ H₂]

/-- The Hilbert space `H₂` is a part of `H`, and the Green operator `R` acts on it as `R₂`. -/
structure IsGreenPart (R : PathOperator H) (R₂ : PathOperator H₂) (ι : H₂ →L[ℝ] H)
    (π : H →L[ℝ] H₂) : Prop where
  comp_eq : π ∘L ι = .id ℝ H₂
  comp_inclusion (f : SquarePaths H₂) :
    R (ι.compLpL 2 volume f) = ι.compLpL 2 volume (R₂ f)
  comp_projection (f : SquarePaths H) :
    π.compLpL 2 volume (R f) = R₂ (π.compLpL 2 volume f)

/-- The map `u` on a part of the values, beside the identity. -/
def partMap (ι : H₂ →L[ℝ] H) (π : H →L[ℝ] H₂) (u : H₂ →L[ℝ] H₂) : H →L[ℝ] H :=
  .id ℝ H + ι ∘L (u - .id ℝ H₂) ∘L π

/-- The part of the values and its copy are rotated. -/
def partRotation (ι : H₂ →L[ℝ] H) (π : H →L[ℝ] H₂) (θ : ℝ) :
    WithLp 2 (H × H₂) →L[ℝ] WithLp 2 (H × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H₂).symm.toContinuousLinearMap ∘L
    ((.fst ℝ H H₂ + ι ∘L ((Real.cos θ - 1) • π ∘L .fst ℝ H H₂ - Real.sin θ • .snd ℝ H H₂)).prod
      (Real.sin θ • π ∘L .fst ℝ H H₂ + Real.cos θ • .snd ℝ H H₂)) ∘L
        (WithLp.prodContinuousLinearEquiv 2 ℝ H H₂).toContinuousLinearMap

/-- The map `u` of the copy is rotated into the part. -/
def rotatedMap (ι : H₂ →L[ℝ] H) (π : H →L[ℝ] H₂) (u : H₂ →L[ℝ] H₂) (θ : ℝ) :
    WithLp 2 (H × H₂) →L[ℝ] WithLp 2 (H × H₂) :=
  partRotation ι π θ ∘L termSum (.id ℝ H) u ∘L partRotation ι π (-θ)

/-- The operator `P` on the part of the values, beside the operator `T`, which is `T₂` on the
part. -/
def insertPart (ι : H₂ →L[ℝ] H) (π : H →L[ℝ] H₂) (T : PathOperator H) (T₂ : PathOperator H₂)
    {p q : ℕ} (P : SquarePaths H₂ × (Fin p → ℝ) →L[ℝ] SquarePaths H₂ × (Fin q → ℝ)) :
    SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ) :=
  .inl ℝ _ _ ∘L T ∘L .fst ℝ _ _ + (ι.compLpL 2 volume).prodMap (.id ℝ _) ∘L
    (P - .inl ℝ _ _ ∘L T₂ ∘L .fst ℝ _ _) ∘L (π.compLpL 2 volume).prodMap (.id ℝ _)

variable {R : PathOperator H} {R₂ : PathOperator H₂} {ι : H₂ →L[ℝ] H} {π : H →L[ℝ] H₂}
  {u v : H₂ →L[ℝ] H₂} {J C : H →L[ℝ] H} {I C₂ : H₂ →L[ℝ] H₂}

namespace HasCommutator

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {R' : PathOperator H'}
  {X X' : H →L[ℝ] H'}

/-- Operators which commute. -/
theorem of_eq (h : ∀ f, R' (X.compLpL 2 volume f) = X.compLpL 2 volume (R f)) :
    HasCommutator R R' X 0 := fun f => by
  have h1 := add_compLpL_apply (0 : H →L[ℝ] H') 0 (R f)
  rw [add_zero, left_eq_add] at h1
  rw [h, sub_self, h1, map_zero]

protected theorem id : HasCommutator R R (.id ℝ H) 0 := by
  have h1 (f : SquarePaths H) : (ContinuousLinearMap.id ℝ H).compLpL 2 volume f = f :=
    Lp.ext ((ContinuousLinearMap.id ℝ H).coeFn_compLpL f)
  exact of_eq fun f => by rw [h1, h1]

theorem smul (h : HasCommutator R R' X X') (r : ℝ) : HasCommutator R R' (r • X) (r • X') :=
  fun f => by
  rw [smul_compLpL, smul_compLpL, smul_apply, smul_apply, smul_apply, map_smul, map_smul, ← h f,
    smul_sub]

end HasCommutator

/-! ### Turns which do not depend on the time -/

section Const

variable {g c : H →L[ℝ] H}

private theorem hasCommutator_of_isTurn (h : ∀ f, fibreMul volume 2 (.const ℝ g) (R f) =
    R (fibreMul volume 2 (.const ℝ g) f + fibreMul volume 2 (.const ℝ c) (R f))) :
    HasCommutator R R g c := fun f => by
  have h1 := h f
  simp only [fibreMul_const, map_add] at h1
  rw [h1, add_sub_cancel_left]

/-- **Turns** which do not depend on the time. -/
theorem isTurn_const_iff : IsTurn R (.const ℝ g) (.const ℝ c) ↔ HasCommutator R R g c ∧
    ∃ g' c' : H →L[ℝ] H, g ∘L g' = .id ℝ H ∧ g' ∘L g = .id ℝ H ∧ g ∘L c' + c ∘L g' = 0 ∧
      HasCommutator R R g' c' := by
  constructor
  · intro h
    obtain ⟨γ', κ', h1, h2, h3, h4⟩ := h.exists_inverse
    have h5 (t : ℝ) : γ' t = γ' 0 := by
      have h5 := congrArg (γ' t ∘L ·) (h1 0)
      change γ' t ∘L g ∘L γ' 0 = γ' t at h5
      rw [← ContinuousLinearMap.comp_assoc] at h5
      exact h5.symm.trans (congrArg (· ∘L γ' 0) (h2 t))
    have h6 (t : ℝ) : κ' t = -(γ' 0 ∘L c ∘L γ' 0) := by
      have h6 := congrArg (γ' 0 ∘L ·) (h3 t)
      change γ' 0 ∘L (g ∘L κ' t + c ∘L γ' t) = γ' 0 ∘L 0 at h6
      rw [h5 t, ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.comp_zero] at h6
      exact eq_neg_of_add_eq_zero_left ((congrArg (· ∘L κ' t + _) (h2 0)).symm.trans h6)
    have h7 : γ' = .const ℝ (γ' 0) := BoundedContinuousFunction.ext h5
    have h8 : κ' = .const ℝ (κ' 0) :=
      BoundedContinuousFunction.ext fun t => (h6 t).trans (h6 0).symm
    rw [h7, h8] at h4
    exact ⟨hasCommutator_of_isTurn h.comm, γ' 0, κ' 0, h1 0, h2 0, h3 0, hasCommutator_of_isTurn h4⟩
  · rintro ⟨h0, g', c', h1, h2, h3, h4⟩
    have h5 {g c : H →L[ℝ] H} (h : HasCommutator R R g c) (f : SquarePaths H) :
        fibreMul volume 2 (.const ℝ g) (R f) =
          R (fibreMul volume 2 (.const ℝ g) f + fibreMul volume 2 (.const ℝ c) (R f)) := by
      rw [fibreMul_const, fibreMul_const, fibreMul_const, map_add, ← h f, add_sub_cancel]
    exact ⟨h5 h0, .const ℝ g', .const ℝ c', fun _ => h1, fun _ => h2, fun _ => h3, h5 h4⟩

/-- Turns act one after the other. -/
theorem IsTurn.const_comp {h d : H →L[ℝ] H} (hg : IsTurn R (.const ℝ g) (.const ℝ c))
    (hh : IsTurn R (.const ℝ h) (.const ℝ d)) :
    IsTurn R (.const ℝ (g ∘L h)) (.const ℝ (c ∘L h + g ∘L d)) := by
  obtain ⟨h0, g', c', h1, h2, h3, h4⟩ := isTurn_const_iff.1 hg
  obtain ⟨k0, h', d', k1, k2, k3, k4⟩ := isTurn_const_iff.1 hh
  refine isTurn_const_iff.2 ⟨h0.comp k0, h' ∘L g', d' ∘L g' + h' ∘L c',
    ContinuousLinearMap.ext fun x => ?_, ContinuousLinearMap.ext fun x => ?_,
      ContinuousLinearMap.ext fun x => ?_, k4.comp h4⟩
  · exact (congrArg g (DFunLike.congr_fun k1 _)).trans (DFunLike.congr_fun h1 x)
  · exact (congrArg h' (DFunLike.congr_fun h2 _)).trans (DFunLike.congr_fun k2 x)
  · have h5 : g (c' x) + c (g' x) = 0 := DFunLike.congr_fun h3 x
    have h6 := congrArg g (DFunLike.congr_fun k3 (g' x))
    change g (h (d' (g' x)) + d (h' (g' x))) = g 0 at h6
    have h7 (x : H) : h (h' x) = x := DFunLike.congr_fun k1 x
    change g (h (d' (g' x) + h' (c' x))) + (c (h (h' (g' x))) + g (d (h' (g' x)))) = 0
    rw [map_add, map_zero] at h6
    rw [map_add, h7, h7, map_add]
    linear_combination (norm := module) h5 + h6

end Const

/-! ### Maps of a part of the values -/

/-- The map `u` of the part is a turn. -/
theorem IsGreenPart.isTurn_partMap (h : IsGreenPart R R₂ ι π)
    (hu : IsTurn R₂ (.const ℝ u) (.const ℝ v)) :
    IsTurn R (.const ℝ (partMap ι π u)) (.const ℝ (ι ∘L v ∘L π)) := by
  have hπ (x : H₂) : π (ι x) = x := DFunLike.congr_fun h.comp_eq x
  obtain ⟨h0, u', v', h1, h2, h3, h4⟩ := isTurn_const_iff.1 hu
  have key {u v : H₂ →L[ℝ] H₂} (h0 : HasCommutator R₂ R₂ u v) :
      HasCommutator R R (partMap ι π u) (ι ∘L v ∘L π) := by
    simpa [partMap, sub_eq_add_neg] using HasCommutator.id.add ((HasCommutator.of_eq
      h.comp_inclusion).comp ((h0.add HasCommutator.id.neg).comp
        (.of_eq fun f => (h.comp_projection f).symm)))
  have key' {u u' : H₂ →L[ℝ] H₂} (h1 : u ∘L u' = .id ℝ H₂) :
      partMap ι π u ∘L partMap ι π u' = .id ℝ H := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h5 : u (u' (π x)) = π x := DFunLike.congr_fun h1 (π x)
    change x + ι (u' (π x) - π x) + ι (u (π (x + ι (u' (π x) - π x))) -
      π (x + ι (u' (π x) - π x))) = x
    rw [map_add π, hπ, add_sub_cancel, h5, map_sub, map_sub]
    abel
  refine isTurn_const_iff.2 ⟨key h0, partMap ι π u', ι ∘L v' ∘L π, key' h1, key' h2,
    ContinuousLinearMap.ext fun x => ?_, key h4⟩
  have h5 : u (v' (π x)) + v (u' (π x)) = 0 := DFunLike.congr_fun h3 (π x)
  change ι (v' (π x)) + ι (u (π (ι (v' (π x)))) - π (ι (v' (π x)))) +
    ι (v (π (x + ι (u' (π x) - π x)))) = 0
  rw [map_add π, hπ, hπ, add_sub_cancel, ← map_add, add_sub_cancel, ← map_add, h5, map_zero]

theorem partRotation_neg (h : π ∘L ι = .id ℝ H₂) (θ : ℝ) :
    partRotation ι π θ ∘L partRotation ι π (-θ) = .id ℝ _ := by
  have hπ (x : H₂) : π (ι x) = x := DFunLike.congr_fun h x
  have h1 := Real.sin_sq_add_cos_sq θ
  refine ContinuousLinearMap.ext fun x => WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · show x.fst + ι ((Real.cos (-θ) - 1) • π x.fst - Real.sin (-θ) • x.snd) +
      ι ((Real.cos θ - 1) • π (x.fst + ι ((Real.cos (-θ) - 1) • π x.fst - Real.sin (-θ) • x.snd)) -
        Real.sin θ • (Real.sin (-θ) • π x.fst + Real.cos (-θ) • x.snd)) = x.fst
    rw [map_add π, hπ, Real.cos_neg, Real.sin_neg, add_assoc, ← map_add]
    refine add_eq_left.2 ((congrArg ι ?_).trans (map_zero ι))
    linear_combination (norm := module) h1 • π x.fst
  · show Real.sin θ • π (x.fst + ι ((Real.cos (-θ) - 1) • π x.fst - Real.sin (-θ) • x.snd)) +
      Real.cos θ • (Real.sin (-θ) • π x.fst + Real.cos (-θ) • x.snd) = x.snd
    rw [map_add π, hπ, Real.cos_neg, Real.sin_neg]
    linear_combination (norm := module) h1 • x.snd

private theorem partRotation_eq (ι : H₂ →L[ℝ] H) (π : H →L[ℝ] H₂) (θ : ℝ) :
    partRotation ι π θ = blockTerm (.id ℝ H + ((Real.cos θ - 1) • ι) ∘L π) ((-Real.sin θ) • ι)
      (Real.sin θ • π) (Real.cos θ • .id ℝ H₂) := by
  refine ContinuousLinearMap.ext fun x => WithLp.ofLp_injective 2 (Prod.ext ?_ rfl)
  show x.fst + ι ((Real.cos θ - 1) • π x.fst - Real.sin θ • x.snd) =
    x.fst + (Real.cos θ - 1) • ι (π x.fst) + (-Real.sin θ) • ι x.snd
  rw [map_sub, map_smul, map_smul]
  module

/-- The rotation commutes with the Green operator. -/
theorem IsGreenPart.isTurn_partRotation (h : IsGreenPart R R₂ ι π) (θ : ℝ) :
    IsTurn (greenSum R R₂) (.const ℝ (partRotation ι π θ)) 0 := by
  have key (θ : ℝ) : HasCommutator (greenSum R R₂) (greenSum R R₂) (partRotation ι π θ) 0 := by
    have h0 : blockTerm (0 : H →L[ℝ] H) (0 : H₂ →L[ℝ] H) (0 : H →L[ℝ] H₂) (0 : H₂ →L[ℝ] H₂) = 0 :=
      ContinuousLinearMap.ext fun x =>
        WithLp.ofLp_injective 2 (Prod.ext (add_zero _) (add_zero _))
    rw [partRotation_eq, ← h0]
    have h1 : HasCommutator R₂ R ι 0 := .of_eq h.comp_inclusion
    have h2 : HasCommutator R R₂ π 0 := .of_eq fun f => (h.comp_projection f).symm
    simpa using (HasCommutator.id.add ((h1.smul (Real.cos θ - 1)).comp h2)).blockTerm
      (h1.smul (-Real.sin θ)) (h2.smul (Real.sin θ))
        (HasCommutator.id.smul (Real.cos θ))
  refine (isTurn_const_iff (c := 0)).2 ⟨key θ, partRotation ι π (-θ), 0,
    partRotation_neg h.comp_eq θ, ?_, ?_, key _⟩
  · simpa using partRotation_neg h.comp_eq (-θ)
  · rw [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero]

/-- **The rotated map** is a turn. -/
theorem IsGreenPart.isTurn_rotatedMap (h : IsGreenPart R R₂ ι π)
    (hu : IsTurn R₂ (.const ℝ u) (.const ℝ v)) (θ : ℝ) :
    IsTurn (greenSum R R₂) (.const ℝ (rotatedMap ι π u θ))
      (.const ℝ (partRotation ι π θ ∘L termSum 0 v ∘L partRotation ι π (-θ))) := by
  have h1 : IsTurn (greenSum R R₂) (.const ℝ (termSum (.id ℝ H) u)) (.const ℝ (termSum 0 v)) := by
    obtain ⟨h0, u', v', h1, h2, h3, h4⟩ := isTurn_const_iff.1 hu
    have key {u v : H₂ →L[ℝ] H₂} (h0 : HasCommutator R₂ R₂ u v) :
        HasCommutator (greenSum R R₂) (greenSum R R₂) (termSum (.id ℝ H) u) (termSum 0 v) := by
      have h1 (A : H →L[ℝ] H) (B : H₂ →L[ℝ] H₂) : termSum A B = blockTerm A 0 0 B :=
        ContinuousLinearMap.ext fun x =>
          WithLp.ofLp_injective 2 (Prod.ext (add_zero _).symm (zero_add _).symm)
      rw [h1, h1]
      have h2 : HasCommutator R₂ R ι 0 := .of_eq h.comp_inclusion
      have h3 : HasCommutator R R₂ π 0 := .of_eq fun f => (h.comp_projection f).symm
      exact HasCommutator.id.blockTerm (by simpa using h2.smul 0) (by simpa using h3.smul 0) h0
    exact isTurn_const_iff.2 ⟨key h0, termSum (.id ℝ H) u', termSum 0 v',
      ContinuousLinearMap.ext fun x => WithLp.ofLp_injective 2
        (Prod.ext rfl (DFunLike.congr_fun h1 x.snd)),
      ContinuousLinearMap.ext fun x => WithLp.ofLp_injective 2
        (Prod.ext rfl (DFunLike.congr_fun h2 x.snd)),
      ContinuousLinearMap.ext fun x => WithLp.ofLp_injective 2
        (Prod.ext (add_zero _) (DFunLike.congr_fun h3 x.snd)), key h4⟩
  have h2 := (h.isTurn_partRotation θ).const_comp (c := 0)
    (h1.const_comp (d := 0) (h.isTurn_partRotation (-θ)))
  rwa [ContinuousLinearMap.comp_zero, add_zero, ContinuousLinearMap.zero_comp, zero_add] at h2

private theorem rotatedMap_apply (h : π ∘L ι = .id ℝ H₂) (u : H₂ →L[ℝ] H₂) (θ : ℝ)
    (x : WithLp 2 (H × H₂)) {w : H₂}
    (hw : (u - .id ℝ H₂) (Real.cos θ • x.snd - Real.sin θ • π x.fst) = w) : rotatedMap ι π u θ x =
      WithLp.toLp 2 (x.fst - Real.sin θ • ι w, x.snd + Real.cos θ • w) := by
  have h1 (y : WithLp 2 (H × H₂)) : termSum (.id ℝ H) u y =
      y + WithLp.toLp 2 (0, (u - .id ℝ H₂) y.snd) :=
    WithLp.ofLp_injective 2 (Prod.ext (add_zero _).symm (add_sub_cancel _ _).symm)
  have h2 : (partRotation ι π (-θ) x).snd = Real.cos θ • x.snd - Real.sin θ • π x.fst := by
    show Real.sin (-θ) • π x.fst + Real.cos (-θ) • x.snd = _
    rw [Real.cos_neg, Real.sin_neg, neg_smul, neg_add_eq_sub]
  have h3 := DFunLike.congr_fun (partRotation_neg h θ) x
  change partRotation ι π θ (partRotation ι π (-θ) x) = x at h3
  show partRotation ι π θ (termSum (.id ℝ H) u (partRotation ι π (-θ) x)) = _
  rw [h1, map_add, h3, h2, hw]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · show x.fst + (0 + ι ((Real.cos θ - 1) • π 0 - Real.sin θ • w)) = x.fst - Real.sin θ • ι w
    rw [map_zero, smul_zero, zero_sub, zero_add, map_neg, map_smul, sub_eq_add_neg]
  · show x.snd + (Real.sin θ • π 0 + Real.cos θ • w) = x.snd + Real.cos θ • w
    rw [map_zero, smul_zero, zero_add]

/-- The map of the copy becomes the map of the part. -/
theorem rotatedMap_pi_div_two (h : π ∘L ι = .id ℝ H₂) (u : H₂ →L[ℝ] H₂) :
    rotatedMap ι π u (Real.pi / 2) = termSum (partMap ι π u) (.id ℝ H₂) := by
  refine ContinuousLinearMap.ext fun x => (rotatedMap_apply h u _ x rfl).trans
    (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · show x.fst - Real.sin (Real.pi / 2) • ι ((u - .id ℝ H₂) (Real.cos (Real.pi / 2) • x.snd -
      Real.sin (Real.pi / 2) • π x.fst)) = x.fst + ι ((u - .id ℝ H₂) (π x.fst))
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_sub, map_neg,
      sub_neg_eq_add]
  · show x.snd + Real.cos (Real.pi / 2) • _ = x.snd
    rw [Real.cos_pi_div_two, zero_smul, add_zero]

/-- The rotated map is complex linear if it is so where it is not the identity. -/
theorem termSum_comp_rotatedMap (h : π ∘L ι = .id ℝ H₂) (hIu : I ∘L u = u ∘L I)
    (hι : J ∘L ι ∘L (u - .id ℝ H₂) = ι ∘L I ∘L (u - .id ℝ H₂))
    (hπ : (u - .id ℝ H₂) ∘L π ∘L J = (u - .id ℝ H₂) ∘L I ∘L π) (θ : ℝ) :
    termSum J I ∘L rotatedMap ι π u θ = rotatedMap ι π u θ ∘L termSum J I := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨w, hw⟩ : ∃ w, (u - .id ℝ H₂) (Real.cos θ • x.snd - Real.sin θ • π x.fst) = w := ⟨_, rfl⟩
  have h1 (y : H₂) : (u - .id ℝ H₂) (I y) = I ((u - .id ℝ H₂) y) :=
    (congrArg (· - I y) (DFunLike.congr_fun hIu y).symm).trans (map_sub I _ _).symm
  have h2 : (u - .id ℝ H₂) (π (J x.fst)) = (u - .id ℝ H₂) (I (π x.fst)) :=
    DFunLike.congr_fun hπ x.fst
  have h3 : (u - .id ℝ H₂) (Real.cos θ • I x.snd - Real.sin θ • π (J x.fst)) = I w := by
    rw [map_sub, map_smul, map_smul, h2, h1, h1, ← hw, map_sub, map_sub, map_smul, map_smul,
      map_smul, map_smul]
  have h4 : J (ι w) = ι (I w) := hw ▸ DFunLike.congr_fun hι _
  refine (congrArg (termSum J I) (rotatedMap_apply h u θ x hw)).trans (Eq.trans ?_
    (rotatedMap_apply h u θ (termSum J I x) h3).symm)
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · show J (x.fst - Real.sin θ • ι w) = J x.fst - Real.sin θ • ι (I w)
    rw [map_sub, map_smul, h4]
  · show I (x.snd + Real.cos θ • w) = I x.snd + Real.cos θ • I w
    rw [map_add, map_smul]

/-- If a complex structure and a turn of the values commute, so do their terms. -/
theorem IsComplexFor.comp_add_eq (hJ : IsComplexFor R J C) (hR : Function.Injective R)
    (hRd : DenseRange R) {g c : H →L[ℝ] H} (hg : IsTurn R (.const ℝ g) (.const ℝ c))
    (hgJ : J ∘L g = g ∘L J) : J ∘L c + C ∘L g = g ∘L C + c ∘L J := by
  have h1 : HasCommutator R R J C := hJ.comm
  have h2 := (isTurn_const_iff.1 hg).1
  rw [add_comm, add_comm (g ∘L C)]
  exact (h1.comp h2).eq hRd hR (hgJ ▸ h2.comp h1)

end FurtherProofs.InstantonKnot
