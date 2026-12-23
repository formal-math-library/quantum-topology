/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.LoopScalars
import Canon.Lemmas.FurtherProofs.BasicBundle.Words
import Canon.Lemmas.FurtherProofs.LaszloLoops.TensorExp

/-!
# Words of loops on the vacuum modules of all levels

Two words of root loops whose loops differ by one without pole on the right have proportional
vectors in the vacuum module of level one.  The vacuum module of level `ℓ` embeds in the `ℓ`-th
tensor power of this module, so the factor there is the `ℓ`-th power of the first one.

## Main definition and results

* `HopfAlgebra.CellDatum.wordApply`: the product of the exponentials of a word at a vector.
* `LieAlgebra.AffineLaurent.exists_tensorPower`: the tensor powers of a module.
* `HopfAlgebra.CellDatum.exists_factor_right`: **the factors at all levels.**
-/

noncomputable section

open LieAlgebra.AffineLaurent CFT Module.End
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineLaurent

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : LevelModule hκ hκs ℓ V)

/-- The tensor powers of a module of the affine algebra. -/
theorem exists_tensorPower (n : ℕ) {ℓ' : ℂ} (hℓ : n * ℓ = ℓ') :
    ∃ π : LevelModule hκ hκs ℓ' (⨂[ℂ] _ : Fin n, V), ∀ u,
      π.toLieHom u = ∑ i, factorMap (fun _ => V) i (ρ.toLieHom u) := by
  refine ⟨⟨{ toFun := fun u => ∑ i, factorMap (fun _ => V) i (ρ.toLieHom u)
             map_add' := fun u v => by simp [Finset.sum_add_distrib]
             map_smul' := fun a u => by simp [Finset.smul_sum]
             map_lie' := fun {u v} => ?_ }, ?_⟩, fun u => rfl⟩
  · simp only [LieRing.of_associative_ring_bracket, Finset.sum_mul_sum]
    rw [Finset.sum_comm (f := fun i j : Fin n => factorMap (fun _ => V) i (ρ.toLieHom v) *
      factorMap (fun _ => V) j (ρ.toLieHom u)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hj => by
      rw [factorMap_commute hj.symm, sub_self]) (by simp), factorMap_mul, factorMap_mul, ← map_sub,
      ← LieRing.of_associative_ring_bracket, LieHom.map_lie]
  · change ∑ i : Fin n, factorMap (fun _ => V) i (ρ.toLieHom (center hκ hκs)) = _
    simp only [ρ.map_center, map_smul, factorMap_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hℓ]

variable {ρ} in
/-- The action of a loop over the complex numbers. -/
theorem seriesAction_one_tmul (hρ : IsSmoothModule ρ) (f : LaurentSeries ℂ) (x : g) (v : V) :
    seriesAction hρ ℂ (f ⊗ₜ x) (1 ⊗ₜ v) = 1 ⊗ₜ ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v := by
  obtain ⟨N, hN⟩ := hρ v
  rw [seriesAction_tmul, one_smul, loop_apply_eq_sum ρ (fun d hd => hN d x hd) (lo := f.order)
    (hi := N) (fun k hk => HahnSeries.coeff_eq_zero_of_lt_order hk) (by omega),
    TensorProduct.tmul_sum, finsum_eq_sum_of_support_subset _ (s := Finset.Icc f.order N)]
  · exact Finset.sum_congr rfl fun k _ => by
      rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  · intro k hk
    by_contra h
    rw [Finset.mem_coe, Finset.mem_Icc, not_and_or, not_le, not_le] at h
    refine hk (?_ : f.coeff k ⊗ₜ[ℂ] modeMap ρ k x v = 0)
    rcases h with h | h
    · rw [HahnSeries.coeff_eq_zero_of_lt_order h, TensorProduct.zero_tmul]
    · rw [show modeMap ρ k x v = 0 from hN _ x fun j hj => HahnSeries.coeff_single_of_ne (by omega),
        TensorProduct.tmul_zero]

variable {ρ} in
/-- The powers of a loop over the complex numbers. -/
theorem pow_seriesAction_one_tmul (hρ : IsSmoothModule ρ) (f : LaurentSeries ℂ) (x : g) (v : V)
    (n : ℕ) : ((seriesAction hρ ℂ (f ⊗ₜ x)).restrictScalars ℂ ^ n) (1 ⊗ₜ v) =
      (TensorProduct.lid ℂ V).symm ((ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) ^ n) v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    exact seriesAction_one_tmul hρ _ _ _

end LieAlgebra.AffineLaurent

section Factors

variable {J : Type*} [Fintype J] [DecidableEq J] {W : J → Type*} [∀ j, AddCommGroup (W j)]
  [∀ j, Module ℂ (W j)] {A : ∀ j, Module.End ℂ (W j)} (hA : ∀ j v, ∃ n, (A j ^ n) v = 0)

include hA

/-- A sum of locally nilpotent endomorphisms of the factors is locally nilpotent. -/
theorem LieAlgebra.exists_pow_sum_factorMap_eq_zero (w : ⨂[ℂ] j, W j) :
    ∃ n, ((∑ j, factorMap W j (A j)) ^ n) w = 0 :=
  Propagation.exists_pow_sum_eq_zero _ _ (fun i j => by
    rcases eq_or_ne i j with rfl | h
    · exact Commute.refl _
    · exact factorMap_commute h _ _) w fun i _ => exists_factorMap_pow_eq_zero (hA i) w

/-- The exponential of a sum of endomorphisms of the factors on a product of vectors. -/
theorem LieAlgebra.expSum_sum_factorMap_tprod (v : ∀ j, W j) :
    LieAlgebra.expSum (∑ j, factorMap W j (A j)) (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ fun j => LieAlgebra.expSum (A j) (v j) :=
  LaszloLoops.locExp_sum_factorMap_tprod hA (LieAlgebra.exists_pow_sum_factorMap_eq_zero hA) v

end Factors

namespace HopfAlgebra.CellDatum

section Words

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum ℂ H ι X Y) {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {ℓ : ℂ} {V : Type*}
  [AddCommGroup V] [Module ℂ V] (ρ : LevelModule hκ hκs ℓ V)

/-- The product of the exponentials of the loops of a word at a vector. -/
def wordApply (w : List (ι × LaurentSeries ℂ)) (v : V) : V :=
  w.foldr (fun p => LieAlgebra.expSum (ρ.toLieHom (loop hκ hκs (p.2 ⊗ₜ D.rootVector p.1)))) v

variable {ρ} in
/-- The vector of a word over the complex numbers. -/
theorem wordVector_eq_tmul (hρ : IsSmoothModule ρ) (v₀ : V) (w : List (ι × LaurentSeries ℂ)) :
    D.wordVector hρ v₀ w = 1 ⊗ₜ D.wordApply ρ w v₀ := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    have h1 : D.wordVector hρ v₀ (p :: w) = LieAlgebra.expSum (k := ℂ)
        ((seriesAction hρ ℂ (p.2 ⊗ₜ D.rootVector p.1)).restrictScalars ℂ)
          (D.wordVector hρ v₀ w) := rfl
    rw [h1, ih]
    refine (finsum_congr fun n => ?_).trans
      ((TensorProduct.lid ℂ V).symm.toAddEquiv.map_finsum _).symm
    rw [pow_seriesAction_one_tmul]
    exact (map_smul (TensorProduct.lid ℂ V).symm _ _).symm

variable {ρ} in
/-- Loops of a root vector act locally nilpotently if the monomial ones do. -/
theorem exists_pow_rootLoop_eq_zero (hρ : IsSmoothModule ρ)
    (hn : ∀ (i : ι) (m : ℤ) (v : V), ∃ k, (modeMap ρ m (D.rootVector i) ^ k) v = 0) (i : ι)
    (f : LaurentSeries ℂ) (v : V) :
    ∃ k, (ρ.toLieHom (loop hκ hκs (f ⊗ₜ D.rootVector i)) ^ k) v = 0 := by
  obtain ⟨k, hk⟩ := exists_pow_restrictScalars_apply_eq_zero hρ (D.form_rootVector_self i hκ)
    (hn i) f (1 ⊗ₜ v)
  rw [pow_seriesAction_one_tmul] at hk
  exact ⟨k, (TensorProduct.lid ℂ V).symm.injective (hk.trans (map_zero _).symm)⟩

/-- Words act on the products of vectors factor by factor. -/
theorem wordApply_tprod {J : Type*} [Fintype J] [DecidableEq J] {ℓ' : ℂ}
    {π : LevelModule hκ hκs ℓ' (⨂[ℂ] _ : J, V)}
    (hπ : ∀ u, π.toLieHom u = ∑ j, factorMap (fun _ => V) j (ρ.toLieHom u))
    (hn : ∀ i f v, ∃ k, (ρ.toLieHom (loop hκ hκs (f ⊗ₜ D.rootVector i)) ^ k) v = 0)
    (w : List (ι × LaurentSeries ℂ)) (v : J → V) :
    D.wordApply π w (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ fun j => D.wordApply ρ w (v j) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change LieAlgebra.expSum (π.toLieHom _) (D.wordApply π w _) = _
    rw [ih, hπ]
    exact LieAlgebra.expSum_sum_factorMap_tprod (fun _ => hn p.1 p.2) _

/-- Maps of modules commute with words. -/
theorem map_wordApply {W : Type*} [AddCommGroup W] [Module ℂ W] {π : LevelModule hκ hκs ℓ W}
    {F : V →ₗ[ℂ] W} (hF : ∀ u v, F (ρ.toLieHom u v) = π.toLieHom u (F v))
    (hn : ∀ i f v, ∃ k, (ρ.toLieHom (loop hκ hκs (f ⊗ₜ D.rootVector i)) ^ k) v = 0)
    (w : List (ι × LaurentSeries ℂ)) (v : V) :
    F (D.wordApply ρ w v) = D.wordApply π w (F v) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    have hpow : ∀ (u) (n : ℕ) (v : V), F ((ρ.toLieHom u ^ n) v) = (π.toLieHom u ^ n) (F v) :=
      fun u n v => by
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, hF, ih, Module.End.mul_apply]
    change F (LieAlgebra.expSum (ρ.toLieHom _) (D.wordApply ρ w v)) =
      LieAlgebra.expSum (π.toLieHom _) (D.wordApply π w (F v))
    obtain ⟨k, hk⟩ := hn p.1 p.2 (D.wordApply ρ w v)
    rw [← ih, LieAlgebra.expSum_eq_sum hk, LieAlgebra.expSum_eq_sum (by rw [← hpow, hk, map_zero]),
      map_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [map_smul, hpow]

end Words

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm}

/-- **Words with the same loop up to a loop without pole on the right have proportional vectors**,
and at level `ℓ` the factor is the power of one number. -/
theorem exists_factor_right [Algebra.FiniteType ℂ H] [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)]
    (N₁ : D.VacuumModule hκ hκs 1) {w w' : List (ι × LaurentSeries ℂ)}
    (h : ∀ a, ((D.wordLoop w')⁻¹ * D.wordLoop w).toAlgHom a ∈ LaurentSeries.degreeGE 0) :
    ∃ c : ℂˣ, ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ),
      D.wordVector N.isSmooth N.v₀ w = (c : ℂ) ^ ℓ • D.wordVector N.isSmooth N.v₀ w' := by
  set j := HahnSeries.ofPowerSeriesAlg ℤ ℂ (A := ℂ)
  have hj : Function.Injective j := HahnSeries.ofPowerSeries_injective
  let ψ : H →ₐ[ℂ] PowerSeries ℂ := (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp
    (((D.wordLoop w')⁻¹ * D.wordLoop w).toAlgHom.codRestrict j.range fun a =>
      LaurentSeries.mem_degreeGE_zero_iff.1 (h a))
  have hψ : pointsMap ℂ H j (Points.ofAlgHom ℂ H ψ) = (D.wordLoop w')⁻¹ * D.wordLoop w :=
    Points.toAlgHom_injective (AlgHom.ext fun a =>
      congrArg Subtype.val ((AlgEquiv.ofInjective j hj).apply_symm_apply _))
  have hline : ∀ u : N₁.V, (∀ (n : ℕ) (x : PointDerivation ℂ H), modeMap N₁.ρ n x u = 0) →
      u ∈ Submodule.span ℂ {N₁.v₀} := fun u hu => N₁.mem_span u fun f hf x => by
    obtain ⟨M, hM⟩ := N₁.isSmooth u
    rw [loop_apply_eq_sum N₁.ρ (fun d hd => hM d x hd) (lo := 0) (hi := M) hf (by omega)]
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Icc.1 hk).1
    rw [hu, smul_zero]
  obtain ⟨c, hc⟩ := D.exists_unit_wordVector N₁.isSmooth N₁.isVacuumModule hline
    (w := w) (w' := w') (eq_mul_of_inv_mul_eq hψ.symm)
  have hinj : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {u v : V},
      (1 : ℂ) ⊗ₜ[ℂ] u = 1 ⊗ₜ[ℂ] v → u = v := fun h => (TensorProduct.lid ℂ _).symm.injective h
  have hc' : D.wordApply N₁.ρ w N₁.v₀ = (c : ℂ) • D.wordApply N₁.ρ w' N₁.v₀ := hinj (by
    rw [← D.wordVector_eq_tmul N₁.isSmooth, hc, D.wordVector_eq_tmul N₁.isSmooth,
      TensorProduct.tmul_smul])
  refine ⟨c, fun ℓ N => ?_⟩
  obtain ⟨π, hπ⟩ := exists_tensorPower N₁.ρ ℓ (ℓ' := ℓ) (by rw [Nat.cast_one, mul_one])
  have hn₁ := D.exists_pow_rootLoop_eq_zero N₁.isSmooth N₁.isVacuumModule.exists_pow_apply_eq_zero
  have hn := D.exists_pow_rootLoop_eq_zero N.isSmooth N.isVacuumModule.exists_pow_apply_eq_zero
  set t : ⨂[ℂ] _ : Fin ℓ, N₁.V := PiTensorProduct.tprod ℂ fun _ => N₁.v₀ with ht
  obtain ⟨F, hF, hFρ⟩ := N.exists_hom _ π t (fun f hf x => by
      rw [hπ, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ht, factorMap_tprod, N₁.isVacuumModule.regular_apply f x hf]
      exact (PiTensorProduct.tprod ℂ).map_coord_zero i (Function.update_self ..)) fun i => by
    rw [hπ]
    exact LieAlgebra.exists_pow_sum_factorMap_eq_zero (fun _ => hn₁ i _) t
  have ht0 : t ≠ 0 := fun h0 => by
    obtain ⟨φ, hφ⟩ := not_forall.1 fun h =>
      N₁.isVacuumModule.ne_zero ((Module.forall_dual_apply_eq_zero_iff ℂ N₁.v₀).1 h)
    have h1 := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiRing ℂ (Fin ℓ)
      (1 : ℂ)).compLinearMap fun _ => φ)) h0
    rw [ht, PiTensorProduct.lift.tprod, map_zero, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one] at h1
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hφ) h1
  have hF0 : Function.Injective F := LinearMap.ker_eq_bot.1 <|
    (N.eq_bot_or_top (LinearMap.ker F) fun u v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      rw [hFρ, hv, map_zero]).resolve_right fun h => ht0 (by
        rw [← hF]
        exact LinearMap.mem_ker.1 (h ▸ Submodule.mem_top))
  rw [D.wordVector_eq_tmul, D.wordVector_eq_tmul, ← TensorProduct.tmul_smul]
  refine congrArg _ (hF0 ?_)
  rw [map_smul, D.map_wordApply N.ρ hFρ hn, D.map_wordApply N.ρ hFρ hn, hF, ht,
    D.wordApply_tprod N₁.ρ hπ hn₁, D.wordApply_tprod N₁.ρ hπ hn₁]
  simp only [hc', MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

end HopfAlgebra.CellDatum

end
