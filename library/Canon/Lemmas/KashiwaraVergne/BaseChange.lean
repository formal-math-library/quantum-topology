import Canon.Lemmas.KashiwaraVergne.MapCoeffBasic

/-!
# Ring homomorphisms of the coefficients commute with the operations on series

A homomorphism of fields `ι : K →+* L`, applied to every coefficient of a noncommutative formal
series (`KV.Ass.mapCoeff ι.toAddMonoidHom`), commutes with

* the substitution of series for the variables (`KV.Ass.mapCoeff_subst`);
* the exponential and the Campbell–Hausdorff series (`KV.Ass.mapCoeff_exp`,
  `KV.Ass.mapCoeff_ch`);
* the values of power series in one variable (`KV.Ass.mapCoeff_evalSeries`);
* tangential derivations, their powers and tangential automorphisms (`KV.mapCoeff_tupleDer`,
  `KV.mapCoeff_tupleDer_pow`, `KV.mapCoeff_tanExp`), the tuple being mapped by `KV.mapTuple`.

The proofs compare the two sides on noncommutative polynomials and use that both sides keep
starting degrees.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K L : Type*} [Field K] [Field L] {X Y : Type*} [Finite X] [Finite Y] {n : ℕ}

namespace Ass

/-- A ring homomorphism `ι` of the coefficients sends the scalar `c` to the scalar `ι c`. -/
private theorem mapCoeff_algebraMap (ι : K →+* L) (c : K) :
    mapCoeff ι.toAddMonoidHom (algebraMap K (Ass K X) c) = algebraMap L (Ass L X) (ι c) := by
  rw [Algebra.algebraMap_eq_smul_one, mapCoeff_smul, mapCoeff_one (map_one ι),
    Algebra.algebraMap_eq_smul_one]

omit [Finite X] [Finite Y] in
/-- Two additive maps from series over `K` to series over `L` that keep starting degrees and
agree on polynomials are equal. -/
private theorem addMonoidHom_ext_of_lift_gen {T T' : Ass K X →+ Ass L Y}
    (hT : ∀ n, ∀ f ∈ degreeGE (gradedPart K X) n, T f ∈ degreeGE (gradedPart L Y) n)
    (hT' : ∀ n, ∀ f ∈ degreeGE (gradedPart K X) n, T' f ∈ degreeGE (gradedPart L Y) n)
    (h : ∀ a, T (FreeAlgebra.lift K (gen : X → Ass K X) a) =
      T' (FreeAlgebra.lift K (gen : X → Ass K X) a)) : T = T' := by
  refine AddMonoidHom.ext fun f => ?_
  apply eq_of_forall_sub_mem_degreeGE
  intro N
  obtain ⟨a, ha⟩ := exists_sub_lift_gen_mem_degreeGE f N
  have h1 := Submodule.sub_mem _ (hT N _ ha) (hT' N _ ha)
  rw [map_sub, map_sub, h a] at h1
  simpa using h1

/-- A ring homomorphism of the coefficients commutes with substitution. -/
theorem mapCoeff_subst (ι : K →+* L) (b : X → Ass K Y) (f : Ass K X) :
    mapCoeff ι.toAddMonoidHom (subst b f) =
      subst (fun x => mapCoeff ι.toAddMonoidHom (b x)) (mapCoeff ι.toAddMonoidHom f) := by
  have key : (mapCoeff ι.toAddMonoidHom : Ass K Y →+ Ass L Y).comp
        (subst b : Ass K X →ₗ[K] Ass K Y).toAddMonoidHom =
      ((subst fun x => mapCoeff ι.toAddMonoidHom (b x) :
        Ass L X →ₗ[L] Ass L Y).toAddMonoidHom).comp
        (mapCoeff ι.toAddMonoidHom : Ass K X →+ Ass L X) := by
    refine addMonoidHom_ext_of_lift_gen (fun n f hf => ?_) (fun n f hf => ?_) fun a => ?_
    · exact mapCoeff_mem_degreeGE _ (subst_mem_degreeGE b hf)
    · exact subst_mem_degreeGE _ (mapCoeff_mem_degreeGE _ hf)
    · change mapCoeff ι.toAddMonoidHom (subst b (FreeAlgebra.lift K (gen : X → Ass K X) a)) =
        subst (fun x => mapCoeff ι.toAddMonoidHom (b x))
          (mapCoeff ι.toAddMonoidHom (FreeAlgebra.lift K (gen : X → Ass K X) a))
      induction a using FreeAlgebra.induction with
      | grade0 r =>
        rw [AlgHom.commutes, subst_algebraMap, mapCoeff_algebraMap, mapCoeff_algebraMap,
          subst_algebraMap]
      | grade1 x =>
        rw [FreeAlgebra.lift_ι_apply, subst_gen, mapCoeff_gen (map_one ι), subst_gen, map_sub,
          mapCoeff_algebraMap, coeff_mapCoeff]
        rfl
      | mul a a' ha ha' =>
        rw [map_mul, subst_mul, mapCoeff_mul, mapCoeff_mul, subst_mul, ha, ha']
      | add a a' ha ha' =>
        rw [map_add, map_add, map_add, map_add, map_add, ha, ha']
  exact DFunLike.congr_fun key f

/-- A ring homomorphism of the coefficients commutes with the exponential. -/
theorem mapCoeff_exp [CharZero K] [CharZero L] (ι : K →+* L) {f : Ass K X}
    (_hf : coeff [] f = 0) :
    mapCoeff ι.toAddMonoidHom (GradedCompletion.exp f) =
      GradedCompletion.exp (mapCoeff ι.toAddMonoidHom f) := by
  refine Ass.ext fun w => ?_
  rw [coeff_mapCoeff, coeff_exp, coeff_exp]
  change ι _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, map_inv₀, map_natCast, ← mapCoeff_pow, coeff_mapCoeff]
  rfl

/-- A ring homomorphism of the coefficients commutes with the Campbell–Hausdorff series. -/
theorem mapCoeff_ch [CharZero K] [CharZero L] (ι : K →+* L) {f g : Ass K X}
    (hf : coeff [] f = 0) (hg : coeff [] g = 0) :
    mapCoeff ι.toAddMonoidHom (ch f g) =
      ch (mapCoeff ι.toAddMonoidHom f) (mapCoeff ι.toAddMonoidHom g) := by
  apply eq_ch_of_exp_eq
  · rw [coeff_mapCoeff, coeff_nil_ch, map_zero]
  · rw [← mapCoeff_exp ι (coeff_nil_ch f g), exp_ch, mapCoeff_mul, mapCoeff_exp ι hf,
      mapCoeff_exp ι hg]

/-- A ring homomorphism of the coefficients commutes with the values of power series in one
variable. -/
theorem mapCoeff_evalSeries (ι : K →+* L) (p : PowerSeries K) (f : Ass K X) :
    mapCoeff ι.toAddMonoidHom (evalSeries p f) =
      evalSeries (PowerSeries.map ι p) (mapCoeff ι.toAddMonoidHom f) := by
  refine Ass.ext fun w => ?_
  rw [coeff_mapCoeff, coeff_evalSeries, coeff_evalSeries]
  change ι _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, PowerSeries.coeff_map, ← mapCoeff_pow, coeff_mapCoeff]
  rfl

end Ass

/-- Additive maps of the coefficients commute with a tangential derivation on a generator. -/
theorem mapCoeff_tupleDer_gen (φ : K →+ L) (a : Fin n → Ass K (Fin n)) (k : Fin n) :
    mapCoeff φ (tupleDer a (gen k)) = tupleDer (mapTuple φ a) (gen k) := by
  rw [tupleDer_gen, tupleDer_gen, map_sub, Ass.mapCoeff_gen_mul, Ass.mapCoeff_mul_gen,
    mapTuple_apply]

/-- A ring homomorphism of the coefficients commutes with tangential derivations. -/
theorem mapCoeff_tupleDer (ι : K →+* L) (a : Fin n → Ass K (Fin n)) (f : Ass K (Fin n)) :
    mapCoeff ι.toAddMonoidHom (tupleDer a f) =
      tupleDer (mapTuple ι.toAddMonoidHom a) (mapCoeff ι.toAddMonoidHom f) := by
  have key : (mapCoeff ι.toAddMonoidHom : Ass K (Fin n) →+ Ass L (Fin n)).comp
        (tupleDer a).toAddMonoidHom =
      ((tupleDer (mapTuple ι.toAddMonoidHom a)).toAddMonoidHom).comp
        (mapCoeff ι.toAddMonoidHom : Ass K (Fin n) →+ Ass L (Fin n)) := by
    refine Ass.addMonoidHom_ext_of_lift_gen (fun m f hf => ?_) (fun m f hf => ?_) fun p => ?_
    · exact Ass.mapCoeff_mem_degreeGE _ (tupleDer_mem_degreeGE a hf)
    · exact tupleDer_mem_degreeGE _ (Ass.mapCoeff_mem_degreeGE _ hf)
    · change mapCoeff ι.toAddMonoidHom
          (tupleDer a (FreeAlgebra.lift K (gen : Fin n → Ass K (Fin n)) p)) =
        tupleDer (mapTuple ι.toAddMonoidHom a)
          (mapCoeff ι.toAddMonoidHom (FreeAlgebra.lift K (gen : Fin n → Ass K (Fin n)) p))
      induction p using FreeAlgebra.induction with
      | grade0 r =>
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, tupleDer_one, smul_zero,
          map_zero, Ass.mapCoeff_smul, Ass.mapCoeff_one (map_one ι), map_smul, tupleDer_one,
          smul_zero]
      | grade1 x =>
        rw [FreeAlgebra.lift_ι_apply, mapCoeff_tupleDer_gen, Ass.mapCoeff_gen (map_one ι)]
      | mul p p' hp hp' =>
        rw [map_mul, tupleDer_mul, map_add, Ass.mapCoeff_mul, Ass.mapCoeff_mul, hp, hp',
          Ass.mapCoeff_mul, tupleDer_mul]
      | add p p' hp hp' =>
        rw [map_add, map_add, map_add, map_add, map_add, hp, hp']
  exact DFunLike.congr_fun key f

/-- A ring homomorphism of the coefficients commutes with the powers of a tangential
derivation. -/
theorem mapCoeff_tupleDer_pow (ι : K →+* L) (a : Fin n → Ass K (Fin n)) (k : ℕ)
    (f : Ass K (Fin n)) :
    mapCoeff ι.toAddMonoidHom ((tupleDer a ^ k) f) =
      (tupleDer (mapTuple ι.toAddMonoidHom a) ^ k) (mapCoeff ι.toAddMonoidHom f) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, mapCoeff_tupleDer, pow_succ,
      Module.End.mul_apply]

/-- A ring homomorphism of the coefficients commutes with tangential automorphisms. -/
theorem mapCoeff_tanExp (ι : K →+* L) (a : Fin n → Ass K (Fin n)) (f : Ass K (Fin n)) :
    mapCoeff ι.toAddMonoidHom (tanExp a f) =
      tanExp (mapTuple ι.toAddMonoidHom a) (mapCoeff ι.toAddMonoidHom f) := by
  refine Ass.ext fun w => ?_
  rw [coeff_mapCoeff, coeff_tanExp, coeff_tanExp]
  change ι _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_inv₀, map_natCast, ← mapCoeff_tupleDer_pow, coeff_mapCoeff]
  rfl

end KV
