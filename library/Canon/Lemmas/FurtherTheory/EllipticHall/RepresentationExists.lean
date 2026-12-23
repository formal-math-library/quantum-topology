/-
The representation of Schiffmann and Vasserot for algebraically independent parameters.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.ExponentialSeries
import Canon.Lemmas.FurtherTheory.EllipticHall.GenericParameters
import Canon.Lemmas.FurtherTheory.EllipticHall.MacdonaldBasis
import Canon.Lemmas.SkeinStructure.Deformation.MacdonaldExists
import Canon.Lemmas.SkeinStructure.EllipticHall.RayMap
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The representation for algebraically independent parameters

Over a field that contains square roots of the parameters the representation of `E^≥` on symmetric
functions exists.  Its operators keep the symmetric functions with coefficients in any smaller field
that contains the parameters, so it exists for all algebraically independent parameters, and it is
the only one of its kind.

## Main results

* `FurtherTheory.exists_ringHom_hallAlgebra`: the elliptic Hall algebra over a larger field.
* `FurtherTheory.isMacdonaldFunction_map`: the Macdonald functions over a larger field.
* `FurtherTheory.exists_sqrt`: square roots of the parameters in the algebraic closure.
* `FurtherTheory.existsUnique_isMacdonaldRepresentation`: there is exactly one representation.
-/

noncomputable section

namespace FurtherTheory

open EllipticHall SymmetricFunction MvPolynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (q t : K)

/-- The constants of the elliptic Hall algebra over a larger field. -/
theorem algebraMap_alpha (i : ℕ) : algebraMap K L (alpha q t i) =
    alpha (algebraMap K L q) (algebraMap K L t) i := by
  simp [alpha]

/-- The elliptic Hall algebra maps to that over a larger field. -/
theorem exists_ringHom_hallAlgebra (hα : alpha q t 1 ≠ 0) :
    ∃ b : HallAlgebra q t →+* HallAlgebra (algebraMap K L q) (algebraMap K L t),
      (∀ c, b (algebraMap K _ c) = algebraMap L _ (algebraMap K L c)) ∧
        ∀ x, b (HallAlgebra.u q t x) = HallAlgebra.u _ _ x := by
  let : Algebra K (HallAlgebra (algebraMap K L q) (algebraMap K L t)) :=
    Algebra.compHom _ (algebraMap K L)
  have hα' : alpha (algebraMap K L q) (algebraMap K L t) 1 ≠ 0 := by
    rwa [← algebraMap_alpha, ne_eq, map_eq_zero]
  have hsmul : ∀ (c : K) (a : HallAlgebra (algebraMap K L q) (algebraMap K L t)),
      c • a = algebraMap K L c • a := fun c a => rfl
  set g : FreeAlgebra K Index →ₐ[K] HallAlgebra (algebraMap K L q) (algebraMap K L t) :=
    FreeAlgebra.lift K fun x => HallAlgebra.u _ _ x
  have hgen : ∀ x, g (gen x) = HallAlgebra.u _ _ x := fun x => FreeAlgebra.lift_ι_apply _ _
  have hterm : ∀ z, g (hallTerm q t z) = hallMap _ _ (hallTerm _ _ z) := fun z => by
    rw [hallTerm_of_ne q t hα, hallTerm_of_ne _ _ hα', map_smul, map_smul, hsmul, map_inv₀,
      algebraMap_alpha, theta, theta, expCoeff, expCoeff, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, map_smul, hsmul, map_inv₀, map_natCast, map_list_prod, map_list_prod,
      List.map_ofFn, List.map_ofFn]
    refine congrArg (fun l : List (HallAlgebra (algebraMap K L q) (algebraMap K L t)) =>
      (c.length.factorial : L)⁻¹ • l.prod) (congrArg List.ofFn (funext fun j => ?_))
    rw [Function.comp_apply, Function.comp_apply, map_smul, map_smul, hgen, hsmul,
      algebraMap_alpha, hallMap_gen]
  have hrel : ∀ ⦃a b⦄, IsHallRelation (hallTerm q t) a b → g a = g b := fun a b h => by
    induction h using IsHallRelation.elim with
    | collinear x y h => rw [map_mul, map_mul, hgen, hgen, u_mul_comm _ _ x y h]
    | triangle x y z hx h hz =>
      rw [map_sub, map_mul, map_mul, hgen, hgen, map_smul, hterm, hsmul, map_intCast,
        u_commutator _ _ x y z hx h hz]
  exact ⟨(RingQuot.liftAlgHom K ⟨g, hrel⟩).toRingHom,
    fun c => (RingQuot.liftAlgHom K ⟨g, hrel⟩).commutes c,
    fun x => (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (hgen x)⟩

variable {q t}

/-- Algebraically independent elements stay so in a larger field. -/
theorem algebraicIndependent_algebraMap [CharZero K] [CharZero L]
    (h : AlgebraicIndependent ℚ ![q, t]) :
    AlgebraicIndependent ℚ ![algebraMap K L q, algebraMap K L t] := by
  have h' := h.map' (f := (algebraMap K L).toRatAlgHom) (algebraMap K L).injective
  convert h' using 1
  funext i
  fin_cases i <;> rfl

/-- The Schur functions over a larger ring. -/
theorem map_schur {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (μ : YoungDiagram) :
    MvPolynomial.map f (schur R μ) = schur S μ := by
  rw [schur, schur, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, complete]
  split_ifs <;> simp

/-- The Macdonald functions over a larger field. -/
theorem isMacdonaldFunction_map [CharZero K] [CharZero L] (hqt : AlgebraicIndependent ℚ ![q, t])
    {μ : YoungDiagram} {P : MvPolynomial ℕ K} (hP : IsMacdonaldFunction q t μ P) :
    IsMacdonaldFunction (algebraMap K L q) (algebraMap K L t) μ
      (MvPolynomial.map (algebraMap K L) P) := by
  have hpair : ∀ A B, schurPairing (algebraMap K L q) (algebraMap K L t) A B =
      algebraMap K L (schurPairing q t A B) := fun A B => by
    simp [schurPairing, Finsupp.prod]
  obtain ⟨P', ⟨_, ht, c', hc', rfl, hu⟩, -⟩ :=
    existsUnique_isMacdonaldFunction (algebraicIndependent_algebraMap (L := L) hqt) μ
  obtain ⟨_, -, c, ⟨h1, h2, h3⟩, rfl, -⟩ := hP
  have hc : IsOrthogonalTriangular (algebraMap K L q) (algebraMap K L t) μ
      (c.mapRange (algebraMap K L) (map_zero _)) := by
    refine ⟨by simp [h1], fun ν hν => h2 ν (Finsupp.support_mapRange hν), fun ν hν hne => ?_⟩
    rw [Finsupp.sum_mapRange_index (by simp)]
    have := congrArg (algebraMap K L) (h3 ν hν hne)
    simpa [Finsupp.sum, hpair] using this
  refine ⟨inferInstance, ht, c', hc', ?_, hu⟩
  rw [← hu _ hc, Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun ν _ => by rw [smul_eq_C_mul, map_mul, map_C, map_schur,
    smul_eq_C_mul]

/-- For algebraically independent parameters no `α_i` vanishes. -/
theorem alpha_ne_zero [CharZero K] (hqt : AlgebraicIndependent ℚ ![q, t]) (i : ℕ) (hi : 0 < i) :
    alpha q t i ≠ 0 := by
  have h : ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → 1 - q ^ a * t ^ b ≠ 0 := fun a b hab e => by
    have := eq_zero_of_zpow_mul_zpow_eq_one hqt (sub_eq_zero.1 e).symm
    omega
  have h1 := h i 0 (by omega)
  have h2 := h 0 (-i) (by omega)
  have h3 := h (-i) i (by omega)
  simp only [zpow_neg, zpow_natCast, zpow_zero, mul_one, one_mul] at h1 h2 h3
  rw [alpha, inv_pow, mul_pow, inv_pow]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) (by exact_mod_cast hi.ne')

open SkeinStructure HallAlgebra in
/-- A representation over a larger field keeps the symmetric functions over the smaller one. -/
theorem exists_isMacdonaldRepresentation_of_extension [CharZero K] [CharZero L]
    (hqt : AlgebraicIndependent ℚ ![q, t])
    {ρ : nonnegative (algebraMap K L q) (algebraMap K L t) →ₐ[L] Module.End L (MvPolynomial ℕ L)}
    (hρ : IsMacdonaldRepresentation (algebraMap K L q) (algebraMap K L t) ρ) :
    ∃ ρ', IsMacdonaldRepresentation q t ρ' ∧ ∀ x hx f,
      ρ (nonnegativeU _ _ x hx) (MvPolynomial.map (algebraMap K L) f) =
        MvPolynomial.map (algebraMap K L) (ρ' (nonnegativeU q t x hx) f) := by
  have hα := alpha_ne_zero hqt
  have hroot := not_root_of_alpha_ne_zero q t hα
  obtain ⟨B, hB⟩ := exists_macdonaldBasis hqt
  obtain ⟨b, hbc, hbu⟩ := exists_ringHom_hallAlgebra (L := L) q t (hα 1 one_pos)
  set j := MvPolynomial.map (σ := ℕ) (algebraMap K L)
  have hj : Function.Injective j := MvPolynomial.map_injective _ (algebraMap K L).injective
  have hjs : ∀ (c : K) f, j (c • f) = algebraMap K L c • j f := fun c f => by
    rw [smul_eq_C_mul, map_mul, map_C, smul_eq_C_mul]
  -- pairs of an element and the operator by which it acts on the smaller space
  let S : Subalgebra K (HallAlgebra q t × Module.End K (MvPolynomial ℕ K)) :=
    { carrier := {p | ∃ a : nonnegative (algebraMap K L q) (algebraMap K L t),
        (a : HallAlgebra _ _) = b p.1 ∧ ∀ f, ρ a (j f) = j (p.2 f)}
      mul_mem' := by
        rintro x y ⟨a, ha, h⟩ ⟨a', ha', h'⟩
        exact ⟨a * a', by rw [Subalgebra.coe_mul, ha, ha', Prod.fst_mul, map_mul], fun f => by
          rw [map_mul, Module.End.mul_apply, h', h, Prod.snd_mul, Module.End.mul_apply]⟩
      add_mem' := by
        rintro x y ⟨a, ha, h⟩ ⟨a', ha', h'⟩
        exact ⟨a + a', by rw [Subalgebra.coe_add, ha, ha', Prod.fst_add, map_add], fun f => by
          rw [map_add, LinearMap.add_apply, h', h, Prod.snd_add, LinearMap.add_apply, map_add]⟩
      algebraMap_mem' := fun c => ⟨algebraMap L _ (algebraMap K L c), by
        rw [Subalgebra.coe_algebraMap, ← hbc]; rfl, fun f => by
        rw [AlgHom.commutes, Module.algebraMap_end_apply, ← hjs]; rfl⟩ }
  have hS : ∀ {p : HallAlgebra q t × Module.End K (MvPolynomial ℕ K)}, p ∈ S ↔
      ∃ a : nonnegative (algebraMap K L q) (algebraMap K L t),
        (a : HallAlgebra _ _) = b p.1 ∧ ∀ f, ρ a (j f) = j (p.2 f) := Iff.rfl
  set π : S →ₐ[K] HallAlgebra q t := (AlgHom.fst K _ _).comp S.val
  have hπ : Function.Injective π := by
    rintro ⟨⟨x, T⟩, a, ha, h⟩ ⟨⟨y, T'⟩, a', ha', h'⟩ (rfl : x = y)
    obtain rfl : a = a' := Subtype.ext (ha.trans ha'.symm)
    exact Subtype.ext (Prod.ext rfl (LinearMap.ext fun f => hj ((h f).symm.trans (h' f))))
  -- the two kinds of generators
  have hvert : ∀ (x : Index) (k : ℤ), (x : ℤ × ℤ) = (0, k) →
      (u q t x, B.constr K fun μ => verticalEigenvalue q t μ k • B μ) ∈ S := fun x k hx => by
    refine hS.2 ⟨nonnegativeU _ _ x (by rw [hx]), ?_, fun f => ?_⟩
    · rw [hbu, coe_nonnegativeU hρ.not_root]
    · induction (B.span_eq ▸ Submodule.mem_top : f ∈ Submodule.span K (Set.range B)) using
        Submodule.span_induction with
      | mem f hf =>
        obtain ⟨μ, rfl⟩ := hf
        rw [hρ.vertical k x _ hx μ _ (isMacdonaldFunction_map hqt ((hB μ _).2 rfl)),
          Module.Basis.constr_basis, hjs]
        simp [verticalEigenvalue, j]
      | zero => simp
      | add f g _ _ hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
      | smul c f _ hf => rw [hjs, map_smul, hf, map_smul, hjs]
  have hq1 : q⁻¹ - 1 ≠ 0 := fun e => hroot 1 one_pos (by
    rw [pow_one]
    exact inv_eq_one.1 (sub_eq_zero.1 e))
  have hhor : ∀ x : Index, (x : ℤ × ℤ) = (1, 0) →
      (u q t x, (q⁻¹ - 1)⁻¹ • LinearMap.mulLeft K (powerSum K 1)) ∈ S := fun x hx => by
    refine hS.2 ⟨nonnegativeU _ _ x (by rw [hx]; exact zero_le_one), ?_, fun f => ?_⟩
    · rw [hbu, coe_nonnegativeU hρ.not_root]
    · have hq1' : (algebraMap K L q)⁻¹ - 1 ≠ 0 := by
        rw [← map_inv₀, ← map_one (algebraMap K L), ← map_sub, ne_eq, map_eq_zero]
        exact hq1
      rw [LinearMap.smul_apply, LinearMap.mulLeft_apply, hjs, map_mul, map_powerSum_ringHom,
        ← hρ.horizontal x (by rw [hx]; exact zero_le_one) hx, smul_smul, map_inv₀, map_sub,
        map_inv₀, map_one, inv_mul_cancel₀ hq1', one_smul]
  have hle : nonnegative q t ≤ π.range := by
    rw [← adjoin_vertical_horizontal q t hα]
    refine Algebra.adjoin_le (Set.image_subset_iff.2 fun x hx => ?_)
    rcases hx with h | h
    · exact ⟨⟨_, hvert x _ (Prod.ext h rfl)⟩, rfl⟩
    · exact ⟨⟨_, hhor x h⟩, rfl⟩
  set E := AlgEquiv.ofInjective π hπ
  set ρ' : nonnegative q t →ₐ[K] Module.End K (MvPolynomial ℕ K) :=
    (((AlgHom.snd K _ _).comp S.val).comp (E.symm : π.range →ₐ[K] S)).comp
      (Subalgebra.inclusion hle) with hρ'
  have hval : ∀ (a : nonnegative q t) (T : Module.End K (MvPolynomial ℕ K)),
      ((a : HallAlgebra q t), T) ∈ S → ρ' a = T := fun a T h => by
    have : Subalgebra.inclusion hle a = E ⟨_, h⟩ := Subtype.ext rfl
    simp only [hρ', AlgHom.comp_apply, this]
    show (E.symm (E ⟨_, h⟩)).1.2 = T
    rw [E.symm_apply_apply]
  refine ⟨ρ', isMacdonaldRepresentation_of hqt (fun x hx h f => ?_) fun k x hx h μ P hP => ?_,
    fun x hx f => ?_⟩
  · rw [hval _ _ (by rw [coe_nonnegativeU hroot]; exact hhor x h), LinearMap.smul_apply,
      smul_inv_smul₀ hq1, LinearMap.mulLeft_apply]
  · rw [hval _ _ (by rw [coe_nonnegativeU hroot]; exact hvert x k h), (hB μ P).1 hP,
      Module.Basis.constr_basis]
  · obtain ⟨⟨⟨a, T⟩, ha⟩, hax : a = _⟩ := hle (nonnegativeU q t x hx).2
    obtain ⟨a', ha', hT⟩ := hS.1 ha
    rw [hval _ T (hax ▸ ha), ← hT]
    refine congrArg (ρ · _) (Subtype.ext ?_)
    rw [ha', hax, coe_nonnegativeU hroot, coe_nonnegativeU hρ.not_root, hbu]

/-- Algebraically independent parameters are the squares of images of two variables in the
algebraic closure. -/
theorem exists_sqrt [CharZero K] (hqt : AlgebraicIndependent ℚ ![q, t]) :
    ∃ (f : FractionRing (MvPolynomial (Fin 2) ℚ) →+* AlgebraicClosure K)
      (r v : (AlgebraicClosure K)ˣ),
      f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0)) = r ∧
      f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1)) = v ∧
      (r : AlgebraicClosure K) ^ 2 = algebraMap K _ q ∧
      (v : AlgebraicClosure K) ^ 2 = algebraMap K _ t := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) q) two_pos
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) t) two_pos
  have hrv : AlgebraicIndependent ℚ ![r, v] := algebraicIndependent_of_pow (a := 2) (b := 2) (by
    rw [hr, hv]
    exact algebraicIndependent_algebraMap hqt)
  exact ⟨IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.1 hrv),
    Units.mk0 r (hrv.ne_zero 0), Units.mk0 v (hrv.ne_zero 1),
    by rw [IsFractionRing.lift_algebraMap]; exact aeval_X _ _,
    by rw [IsFractionRing.lift_algebraMap]; exact aeval_X _ _, hr, hv⟩

open SkeinStructure HallAlgebra in
/-- **The representation of Schiffmann and Vasserot** exists for algebraically independent
parameters, and it is the only one of its kind. -/
theorem existsUnique_isMacdonaldRepresentation [CharZero K]
    (hqt : AlgebraicIndependent ℚ ![q, t]) : ∃! ρ, IsMacdonaldRepresentation q t ρ := by
  have hα := alpha_ne_zero hqt
  have hq1 : q⁻¹ - 1 ≠ 0 := fun e => by
    have := (eq_zero_of_zpow_mul_zpow_eq_one hqt (a := -1) (b := 0)
      (by simpa using sub_eq_zero.1 e)).1
    omega
  refine existsUnique_of_exists_of_unique ?_ fun ρ ρ' h h' =>
    isMacdonaldRepresentation_unique hα hq1 (span_isMacdonaldFunction hqt) h h'
  obtain ⟨f, r, v, hfr, hfv, hr, hv⟩ := exists_sqrt hqt
  have h := Deformation.exists_isMacdonaldRepresentation f hfr hfv
  rw [hr, hv] at h
  obtain ⟨ρ, hρ⟩ := h
  exact (exists_isMacdonaldRepresentation_of_extension hqt hρ).imp fun _ => And.left

end FurtherTheory

end
