/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.DenseForms
import Canon.Lemmas.FurtherProofs.BasicBundle.WordBaseChange
import Canon.Lemmas.FurtherProofs.BasicBundle.WordLevel
import Canon.Lemmas.FurtherProofs.BasicBundle.WordSpan

/-!
# The operators of words on a curve

A word in the root elements with coefficients in the functions on the overlap of two charts of a
curve acts on each vacuum module with parameters.

## Main definitions

* `HopfAlgebra.CellDatum.VacuumModule.operator`: the operator of a word.
* `HopfAlgebra.CellDatum.VacuumModule.act`: the action of the functions with values in the Lie
  algebra.
-/

noncomputable section

open LieAlgebra.AffineLaurent TensorProduct WithConv
open ClassicalLanglands.Picard (TwoChartCurve)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra.CellDatum

section

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum ℂ H ι X Y)
  {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {ℓ : ℂ} {V : Type*}
  [AddCommGroup V] [Module ℂ V] {ρ : LevelModule hκ hκs ℓ V} (hρ : IsSmoothModule ρ)
  (hn : ∀ (i : ι) (m : ℤ) (v : V), ∃ k, (modeMap ρ m (D.rootVector i) ^ k) v = 0)
  {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Words of constant loops conjugate the action of loops without a scalar. -/
theorem wordOperator_seriesAction_of_constant {w : List (ι × LaurentSeries R)}
    (hw : ∀ p ∈ w, LaurentSeries.derivative R p.2 = 0)
    {x x' : LaurentSeries R ⊗[ℂ] PointDerivation ℂ H}
    (h : toConv (loopForm x') * (D.wordLoop w).toConvForm =
      (D.wordLoop w).toConvForm * toConv (loopForm x)) (z : R ⊗[ℂ] V) :
    D.wordOperator hρ hn w (seriesAction hρ R x z) =
      seriesAction hρ R x' (D.wordOperator hρ hn w z) := by
  induction w generalizing x x' with
  | nil =>
    have h1 : toConv (loopForm x') * 1 = 1 * toConv (loopForm x) := h
    rw [mul_one, one_mul] at h1
    rw [loopForm_injective (WithConv.toConv_injective h1)]
    rfl
  | cons p w ih =>
    obtain ⟨y, hy⟩ := exists_toConv_loopForm_mul_eq (D.wordLoop w) x
    have h1 : toConv (loopForm x') * (D.x p.1 p.2).toConvForm =
        (D.x p.1 p.2).toConvForm * toConv (loopForm y) := by
      have h2 := congrArg (· * ((D.wordLoop w)⁻¹).toConvForm) h
      have h3 : (D.wordLoop (p :: w)).toConvForm =
          (D.x p.1 p.2).toConvForm * (D.wordLoop w).toConvForm := by
        rw [← Points.toConvForm_mul]
        rfl
      rw [h3, mul_assoc (D.x p.1 p.2).toConvForm, ← hy] at h2
      simpa only [mul_assoc, Points.toConvForm_mul_toConvForm_inv, mul_one] using h2
    obtain ⟨N, hN⟩ := D.exists_pow_loopAd_eq_zero (R := R) p.1
    have hx : (loopAd p.2 (D.rootVector p.1) ^ N) y = 0 := by rw [hN, LinearMap.zero_apply]
    have h0 : expResidue κ p.2 (D.rootVector p.1) N y = 0 := by
      have h4 : loopResidue κ p.2 (D.rootVector p.1) = 0 := TensorProduct.ext' fun f u => by
        change κ (D.rootVector p.1) u • (LaurentSeries.derivative R p.2 * f).coeff (-1) = 0
        rw [hw p (by simp), zero_mul, HahnSeries.coeff_zero, smul_zero]
      rw [expResidue, h4]
      simp
    rw [wordOperator_cons, ih (fun q hq => hw q (by simp [hq])) hy, loopExp_seriesAction _ _ _ _ hx,
      h0, smul_zero, zero_smul, add_zero, D.eq_truncExp_of_mul_x p.1 hx h1, wordOperator_cons]

end

namespace VacuumModule

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {ℓ : ℕ}
  (N : D.VacuumModule hκ hκs ℓ) {C : TwoChartCurve ℂ} (E : C.Disc)
  {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- The operator of a word on the curve. -/
def operator (w : List (ι × R ⊗[ℂ] C.A)) : Module.End R (R ⊗[ℂ] N.V) :=
  (D.wordOperator N.isSmooth N.isVacuumModule.exists_pow_apply_eq_zero
    (w.map fun p => (p.1, LaurentSeries.expand E.exp R p.2))).toLinearMap

theorem operator_append (v w : List (ι × R ⊗[ℂ] C.A)) :
    N.operator E (v ++ w) = N.operator E v * N.operator E w := by
  refine LinearMap.ext fun z => ?_
  rw [operator, List.map_append]
  exact D.wordOperator_append N.isSmooth _ _ _ z

/-- The value of a linear form at a word. -/
theorem value_eq_operator (χ : Module.Dual ℂ N.V) (w : List (ι × R ⊗[ℂ] C.A)) :
    N.value E χ w = evalForm R χ (N.operator E w (1 ⊗ₜ N.v₀)) :=
  congrArg _ (D.wordOperator_vacuum N.isSmooth _ _ _).symm

/-- Change of parameters in the operator of a word. -/
theorem operator_map_tmul (f : R →ₐ[ℂ] S) (w : List (ι × R ⊗[ℂ] C.A)) (z : N.V) :
    N.operator E (w.map (Prod.map id (Algebra.TensorProduct.map f (AlgHom.id ℂ C.A)))) (1 ⊗ₜ z) =
      f.toLinearMap.rTensor N.V (N.operator E w (1 ⊗ₜ z)) := by
  refine (D.wordOperator_vacuum N.isSmooth _ z _).trans (Eq.trans ?_ (congrArg _
    (D.wordOperator_vacuum N.isSmooth _ z _).symm))
  rw [D.rTensor_wordVector f N.isSmooth N.isVacuumModule.exists_pow_apply_eq_zero, List.map_map,
    List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => Prod.ext rfl ?_
  exact (DFunLike.congr_fun (LaurentSeries.mapCoeffAlgHom_comp_expand E.exp f) p.2).symm

/-- The action of the functions on the overlap with values in the Lie algebra. -/
def act : C.A ⊗[ℂ] PointDerivation ℂ H →ₗ[ℂ] Module.End ℂ N.V :=
  N.ρ.toLieHom.toLinearMap ∘ₗ loop hκ hκs ∘ₗ LinearMap.rTensor (PointDerivation ℂ H)
    { toFun := E.exp
      map_add' := map_add E.exp
      map_smul' := fun c a => (E.exp_smul c a).trans HahnSeries.C_mul_eq_smul }

theorem act_tmul (a : C.A) (x : PointDerivation ℂ H) :
    N.act E (a ⊗ₜ x) = N.ρ.toLieHom (loop hκ hκs (E.exp a ⊗ₜ x)) :=
  rfl

/-- The commutators of the action. -/
theorem act_mul_sub_mul (a b : C.A) (x y : PointDerivation ℂ H) :
    N.act E (a ⊗ₜ x) * N.act E (b ⊗ₜ y) - N.act E (b ⊗ₜ y) * N.act E (a ⊗ₜ x) =
      N.act E ((a * b) ⊗ₜ ⁅x, y⁆) +
        (ℓ * (LaurentSeries.residuePairing ℂ (E.exp a) (E.exp b) * κ x y)) • 1 := by
  rw [act_tmul, act_tmul, ← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, loop_lie_loop,
    map_add, map_smul, N.ρ.map_center, smul_smul, act_tmul, map_mul, mul_comm (ℓ : ℂ)]

/-- The action of a root loop with parameters. -/
theorem seriesAction_expand_tmul (r : R) (a : C.A) (x : PointDerivation ℂ H) :
    seriesAction N.isSmooth R (LaurentSeries.expand E.exp R (r ⊗ₜ a) ⊗ₜ x) =
      r • (N.act E (a ⊗ₜ x)).baseChange R := by
  refine TensorProduct.AlgebraTensorModule.ext fun s v => ?_
  have h := rTensor_seriesAction (Algebra.ofId ℂ R) N.isSmooth (E.exp a) x (1 ⊗ₜ v)
  rw [seriesAction_one_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, map_one, seriesAction_tmul, one_smul] at h
  rw [seriesAction_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul, act_tmul,
    ← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul', h, smul_eq_mul, mul_one, smul_comm r,
    smul_finsum' r (finite_support_tmul_modeMap N.isSmooth _ x v)]
  refine congrArg (s • ·) (finsum_congr fun n => ?_)
  rw [LaurentSeries.expand_tmul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    TensorProduct.smul_tmul']
  rfl

/-- The operator of a letter. -/
theorem operator_singleton_apply (i : ι) (b : R ⊗[ℂ] C.A) (z : R ⊗[ℂ] N.V) :
    N.operator E [(i, b)] z = LieAlgebra.expSum (k := ℂ) ((seriesAction N.isSmooth R
      (LaurentSeries.expand E.exp R b ⊗ₜ D.rootVector i)).restrictScalars ℂ) z :=
  rfl

/-- The operator of a letter to first order. -/
theorem operator_singleton_of_sq_eq_zero {s : R} (hs : s * s = 0) (i : ι) (a : C.A) :
    N.operator E [(i, s ⊗ₜ a)] = 1 + s • (N.act E (a ⊗ₜ D.rootVector i)).baseChange R := by
  refine LinearMap.ext fun z => ?_
  rw [operator_singleton_apply, seriesAction_expand_tmul, LieAlgebra.expSum_eq_sum (N := 2)]
  · simp [Finset.sum_range_succ]
  · rw [pow_two, Module.End.mul_apply, LinearMap.restrictScalars_apply,
      LinearMap.restrictScalars_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      smul_smul, hs, zero_smul]

/-- The operators of the letters of one root. -/
theorem operator_singleton_add (i : ι) (a b : R ⊗[ℂ] C.A) :
    N.operator E [(i, a + b)] = N.operator E [(i, a), (i, b)] := by
  have he := D.form_rootVector_self i hκ
  have hn (f : LaurentSeries R) := exists_pow_restrictScalars_apply_eq_zero N.isSmooth he
    (N.isVacuumModule.exists_pow_apply_eq_zero i) f
  let A (f : LaurentSeries R) : Module.End ℂ (R ⊗[ℂ] N.V) :=
    (seriesAction N.isSmooth R (f ⊗ₜ D.rootVector i)).restrictScalars ℂ
  have hA (f h : LaurentSeries R) : A (f + h) = A f + A h := by
    rw [← LinearMap.restrictScalars_add, ← map_add, ← TensorProduct.add_tmul]
  have hc (f h : LaurentSeries R) : Commute (A f) (A h) := LinearMap.ext fun v =>
    LinearMap.congr_fun (seriesAction_commute N.isSmooth he f h).eq v
  refine LinearMap.ext fun z => ?_
  have h0 := fun v => hn (LaurentSeries.expand E.exp R (a + b)) v
  have h1 := LaszloLoops.locExp_add_apply (hc (LaurentSeries.expand E.exp R a)
    (LaurentSeries.expand E.exp R b)) (hn _) (hn _) (by
      rw [← hA, ← map_add]
      exact h0) z
  refine Eq.trans ?_ h1
  exact LinearMap.congr_fun (LaszloLoops.locExp_congr (by rw [← hA, ← map_add]) h0 _) z

/-- Words of constants conjugate the action of functions with values in the Lie algebra. -/
theorem operator_constant_mul [Algebra.FiniteType ℂ H] {c : List (ι × ℂ)}
    {ξ η : PointDerivation ℂ H}
    (h : toConv (PointDerivation.toForm ℂ H η) * (D.word c).toConvForm =
      (D.word c).toConvForm * toConv (PointDerivation.toForm ℂ H ξ)) (a : C.A) :
    N.operator E (c.map (Prod.map id (algebraMap ℂ (R ⊗[ℂ] C.A)))) *
        (N.act E (a ⊗ₜ ξ)).baseChange R =
      (N.act E (a ⊗ₜ η)).baseChange R *
        N.operator E (c.map (Prod.map id (algebraMap ℂ (R ⊗[ℂ] C.A)))) := by
  have hE (r : ℂ) : LaurentSeries.expand E.exp R (algebraMap ℂ _ r) =
      algebraMap ℂ (LaurentSeries R) r := by
    rw [Algebra.TensorProduct.algebraMap_apply, LaurentSeries.expand_tmul, map_one, map_one,
      mul_one]
    rfl
  have hc : D.wordLoop ((c.map (Prod.map id (algebraMap ℂ (R ⊗[ℂ] C.A)))).map fun p =>
      (p.1, LaurentSeries.expand E.exp R p.2)) =
      pointsMap ℂ H (Algebra.ofId ℂ (LaurentSeries R)) (D.word c) := by
    rw [D.map_word, List.map_map]
    exact congrArg D.wordLoop (List.map_congr_left fun p _ => Prod.ext rfl (hE p.2))
  have hs (ζ : PointDerivation ℂ H) : (N.act E (a ⊗ₜ ζ)).baseChange R = seriesAction N.isSmooth R
      (LaurentSeries.expand E.exp R (1 ⊗ₜ a) ⊗ₜ ζ) := by
    rw [N.seriesAction_expand_tmul, one_smul]
  rw [hs, hs]
  refine LinearMap.ext fun z => D.wordOperator_seriesAction_of_constant N.isSmooth _
    (fun p hp => ?_) (by
      rw [hc]
      exact toConv_loopForm_tmul_mul h _) z
  simp only [List.map_map, List.mem_map] at hp
  obtain ⟨q, -, rfl⟩ := hp
  refine (congrArg (LaurentSeries.derivative R) (hE q.2)).trans
    ((LaurentSeries.hasseDeriv_single (R := R) 1 0 _).trans ?_)
  rw [Nat.cast_one, Ring.choose_one_right, zero_smul, map_zero]

end VacuumModule

end HopfAlgebra.CellDatum
