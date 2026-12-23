/-
The homology of a drawn diagram with one pigment is the ring of coefficients.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaOne.Proofs.Value
import Canon.FoamCategories.SweepAround.Proofs.OnePigment.Values

/-!
# The homology with one pigment

For a diagram of strands of colour one the complex at `x = 0` with coefficients in `k` is `k` in
bidegree zero, by the constant term of the polynomial of a chain, and zero elsewhere.  A chain map
whose root value is a power of the value of a sphere multiplies this number by that sign.

## Main definitions

* `KhovanovStudies.LasagnaOne.chainValue`: the number of a special chain of degree zero.
* `KhovanovStudies.LasagnaOne.homValue`: the number of a class.

## Main results

* `KhovanovStudies.LasagnaOne.bijective_homValue`
* `KhovanovStudies.LasagnaOne.homValue_homologyMap`
-/

noncomputable section

open GlFoam FoamCat TensorProduct
open scoped DirectSum
open FloerLinks.RootValue FloerLinks.Monochrome FloerLinks.TangleMaps
open FloerLinks.OnePigment

namespace KhovanovStudies.LasagnaOne

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The constant term of a symmetric polynomial. -/
def constantTerm : SymPoly 1 ℤ →+* ℤ :=
  (MvPolynomial.constantCoeff (R := ℤ) (σ := Fin 1)).comp
    (MvPolynomial.symmetricSubalgebra (Fin 1) ℤ).val.toRingHom

variable (k : Type) [CommRing k] {D : DrawnDiagram} (hD : D.IsUncoloured)

/-- The constant term of a chain of degree zero. -/
def chainConstant : D.Chain 1 ℤ 0 →ₗ[ℤ] ℤ :=
  (constantTerm.toAddMonoidHom.toIntLinearMap).comp ((chainPoly hD).restrictScalars ℤ)

/-- The chains without constant term are the multiples of the polynomials without one. -/
theorem ker_chainConstant :
    LinearMap.ker (chainConstant hD) =
      (DrawnDiagram.augmentationIdeal 1 ℤ •
        (⊤ : Submodule (SymPoly 1 ℤ) (D.Chain 1 ℤ 0))).restrictScalars ℤ := by
  ext x
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem]
  constructor
  · intro hx
    obtain ⟨g, hg⟩ := (bijective_chainPoly hD).2 1
    have e : x = chainPoly hD x • g := (bijective_chainPoly hD).1 (by
      rw [map_smul, hg, smul_eq_mul, mul_one])
    rw [e]
    exact Submodule.smul_mem_smul (RingHom.mem_ker.2 hx) Submodule.mem_top
  · intro hx
    refine Submodule.smul_induction_on hx (fun r hr y _ => ?_)
      fun a b ha hb => by rw [map_add, ha, hb, add_zero]
    show constantTerm (chainPoly hD (r • y)) = 0
    rw [map_smul, smul_eq_mul, map_mul, show constantTerm r = 0 from RingHom.mem_ker.1 hr, zero_mul]

/-- The reduced chains of degree zero are the integers. -/
def reducedConstant : D.ReducedChain 1 ℤ 0 ≃ₗ[ℤ] ℤ :=
  (Submodule.Quotient.restrictScalarsEquiv ℤ _).symm.trans
    ((Submodule.quotEquivOfEq _ _ (ker_chainConstant hD).symm).trans
      ((chainConstant hD).quotKerEquivOfSurjective fun n => by
        obtain ⟨x, hx⟩ := (bijective_chainPoly hD).2 (n : SymPoly 1 ℤ)
        exact ⟨x, (congrArg constantTerm hx).trans (map_intCast constantTerm n)⟩))

/-- The number of a special chain of degree zero. -/
def chainValue : D.SpecialChain 1 ℤ k 0 ≃ₗ[k] k :=
  ((reducedConstant hD).baseChange ℤ k).trans (TensorProduct.AlgebraTensorModule.rid ℤ k k)

/-- The number of a simple chain. -/
theorem chainValue_tmul (a : k) (x : D.Chain 1 ℤ 0) :
    chainValue k hD (a ⊗ₜ[ℤ] Submodule.Quotient.mk x) =
      ((constantTerm (chainPoly hD x) : ℤ) : k) * a := by
  rw [← zsmul_eq_mul]
  rfl

variable {k}

include hD in
/-- There are no special chains outside degree zero. -/
theorem subsingleton_specialChain {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (D.SpecialChain 1 ℤ k i) := by
  have := subsingleton_chain_of_ne_zero hD hi
  infer_instance

include hD in
/-- The differentials vanish. -/
theorem specialDifferential_eq_zero (i i' : ℤ) (h : i ≠ 0 ∨ i' ≠ 0) :
    D.specialDifferential 1 ℤ k i i' = 0 := by
  rcases h with h | h
  · have := subsingleton_specialChain (k := k) hD h
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
  · have := subsingleton_specialChain (k := k) hD h
    exact Subsingleton.elim _ _

include hD in
/-- The special chains lie in quantum degree zero. -/
theorem specialPart_eq_bot {j : ℤ} (hj : j ≠ 0) : D.specialPart 1 ℤ k 0 j = ⊥ := by
  rw [DrawnDiagram.specialPart, Submodule.baseChange_eq_span, Submodule.span_eq_bot]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine (chainValue k hD).injective ?_
  rw [map_zero]
  show chainValue k hD ((1 : k) ⊗ₜ[ℤ] Submodule.Quotient.mk x) = 0
  rw [chainValue_tmul, show constantTerm (chainPoly hD x) = 0 from
    constantCoeff_chainPoly_eq_zero hD hj hx, Int.cast_zero, zero_mul]

include hD in
/-- All special chains have quantum degree zero. -/
theorem specialPart_zero_eq_top : D.specialPart 1 ℤ k 0 0 = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul a y =>
    induction y using Submodule.Quotient.induction_on with
    | _ x =>
      have hx : x ∈ ⨆ j, D.chainPart 1 ℤ 0 j := by
        rw [DrawnDiagram.iSup_chainPart]
        exact Submodule.mem_top
      induction hx using Submodule.iSup_induction' with
      | mem j x hx =>
        rcases eq_or_ne j 0 with rfl | hj
        · exact Submodule.tmul_mem_baseChange_of_mem _ ⟨x, hx, rfl⟩
        · have h : a ⊗ₜ[ℤ] Submodule.Quotient.mk x ∈ D.specialPart 1 ℤ k 0 j :=
            Submodule.tmul_mem_baseChange_of_mem _ ⟨x, hx, rfl⟩
          rw [specialPart_eq_bot hD hj, Submodule.mem_bot] at h
          rw [h]
          exact zero_mem _
      | zero => simp
      | add x y _ _ hx hy =>
        rw [Submodule.Quotient.mk_add, TensorProduct.tmul_add]
        exact add_mem hx hy

include hD in
/-- There is no homology outside bidegree zero. -/
theorem subsingleton_specialHomology {p : ℤ × ℤ} (hp : p ≠ 0) :
    Subsingleton (D.specialHomology 1 ℤ k p.1 p.2 : Type) := by
  obtain ⟨i, j⟩ := p
  suffices h : Subsingleton (D.specialPart 1 ℤ k i j) by
    show Subsingleton (↥(D.specialPart 1 ℤ k i j ⊓ _) ⧸ _)
    have : Subsingleton ↥(D.specialPart 1 ℤ k i j ⊓
        LinearMap.ker (D.specialDifferential 1 ℤ k i (i + 1))) :=
      (Submodule.inclusion_injective (inf_le_left)).subsingleton
    exact (Submodule.Quotient.mk_surjective _).subsingleton
  rcases eq_or_ne i 0 with rfl | hi
  · have hj : j ≠ 0 := fun h => hp (by rw [h]; rfl)
    rw [specialPart_eq_bot hD hj]
    infer_instance
  · have := subsingleton_specialChain (k := k) hD hi
    infer_instance

include hD in
/-- Boundaries have the number zero. -/
theorem chainValue_boundary {x : D.SpecialChain 1 ℤ k 0}
    (hx : x ∈ (D.specialPart 1 ℤ k (0 - 1) 0).map (D.specialDifferential 1 ℤ k (0 - 1) 0)) :
    chainValue k hD x = 0 := by
  obtain ⟨y, -, rfl⟩ := Submodule.mem_map.1 hx
  rw [specialDifferential_eq_zero hD (0 - 1) 0 (.inl (by norm_num)), LinearMap.zero_apply, map_zero]

variable (k) in
/-- The number of a cycle of bidegree zero. -/
def cycleValue :
    ↥(D.specialPart 1 ℤ k 0 0 ⊓ LinearMap.ker (D.specialDifferential 1 ℤ k 0 (0 + 1))) →ₗ[k] k :=
  (chainValue k hD).toLinearMap.comp (Submodule.subtype _)

variable (k) in
set_option maxHeartbeats 1000000 in
/-- The number of a class of bidegree zero. -/
def bidegreeValue : (D.specialHomology 1 ℤ k 0 0 : Type) →ₗ[k] k :=
  Submodule.liftQ _ (cycleValue k hD) fun x hx => chainValue_boundary hD (x := x.1) hx

/-- Classes of bidegree zero are numbers. -/
theorem bijective_bidegreeValue : Function.Bijective (bidegreeValue k hD) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun a => ?_⟩
  · induction z using Submodule.Quotient.induction_on with
    | _ c =>
      have h : c = 0 := Subtype.ext ((chainValue k hD).injective
        ((show chainValue k hD c.1 = 0 from hz).trans (map_zero _).symm))
      rw [h]
      rfl
  · refine ⟨Submodule.Quotient.mk ⟨(chainValue k hD).symm a, ?_, ?_⟩,
      (chainValue k hD).apply_symm_apply a⟩
    · rw [specialPart_zero_eq_top hD]
      exact Submodule.mem_top
    · show D.specialDifferential 1 ℤ k 0 (0 + 1) _ = 0
      rw [specialDifferential_eq_zero hD 0 (0 + 1) (.inr (by norm_num))]
      rfl

variable (k) in
/-- The number of a class. -/
def homValue : KhR 1 k D →ₗ[k] k :=
  (bidegreeValue k hD).comp (KhR.proj 1 k D 0 0)

/-- The number of a class in bidegree zero. -/
theorem homValue_lof_zero (z : (D.specialHomology 1 ℤ k 0 0 : Type)) :
    homValue k hD (KhR.of 1 k D 0 0 z) = bidegreeValue k hD z :=
  congrArg (bidegreeValue k hD) (KhR.proj_of_self 0 0 z)

/-- The number of the class of a cycle of homological degree zero. -/
theorem homValue_lof (j : ℤ)
    (c : ↥(D.specialPart 1 ℤ k 0 j ⊓ LinearMap.ker (D.specialDifferential 1 ℤ k 0 (0 + 1)))) :
    homValue k hD (KhR.of 1 k D 0 j (Submodule.Quotient.mk c)) = chainValue k hD c.1 := by
  rcases eq_or_ne j 0 with rfl | hj
  · exact homValue_lof_zero hD _
  · have h : c.1 = 0 := (Submodule.mem_bot k).1 ((specialPart_eq_bot hD hj).le c.2.1)
    rw [h, map_zero, show c = 0 from Subtype.ext h]
    exact (congrArg (homValue k hD) (LinearMap.map_zero _)).trans (map_zero _)

/-- **A class is its number.** -/
theorem bijective_homValue : Function.Bijective (homValue k hD) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => KhR.ext_proj fun i j => ?_, fun a => ?_⟩
  · rcases eq_or_ne (i, j) 0 with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [map_zero]
      exact (bijective_bidegreeValue hD).1 (hz.trans (map_zero _).symm)
    · exact (subsingleton_specialHomology hD h).elim _ _
  · obtain ⟨z, hz⟩ := (bijective_bidegreeValue hD).2 a
    exact ⟨KhR.of 1 k D 0 0 z, (homValue_lof_zero hD z).trans hz⟩

include hD in
/-- All classes have bidegree zero. -/
theorem part_zero_eq_top : KhR.part 1 k D 0 = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  refine KhR.induction_on z (zero_mem _) (fun i j y => ?_) fun a b ha hb => add_mem ha hb
  rcases eq_or_ne (i, j) 0 with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨y, rfl⟩
  · have := subsingleton_specialHomology (k := k) hD h
    rw [Subsingleton.elim y 0, map_zero]
    exact zero_mem _

include hD in
/-- Other bidegrees are zero. -/
theorem part_eq_bot {p : ℤ × ℤ} (hp : p ≠ 0) : KhR.part 1 k D p = ⊥ := by
  rw [KhR.part, LinearMap.range_eq_bot]
  have := subsingleton_specialHomology (k := k) hD hp
  exact LinearMap.ext fun y => by rw [Subsingleton.elim y 0, map_zero, LinearMap.zero_apply]

variable {D' : DrawnDiagram} (hD' : D'.IsUncoloured)

include hD in
/-- A chain map multiplies root values by its monochrome value. -/
theorem rootValue_map (f : D.Chain 1 ℤ 0 →ₗ[SymPoly 1 ℤ] D'.Chain 1 ℤ 0) (x : D.Chain 1 ℤ 0) :
    rootValue D' (0 : Fin 1) (f x) =
      rootValue D (0 : Fin 1) x * monochromeValue hD 0 f := by
  have hx : (1 : RatFunInt 1) ⊗ₜ[SymPoly 1 ℤ] x =
      rootValue D (0 : Fin 1) x • monochromeCycle hD 0 :=
    monochromeFunctional_injective hD (by
      rw [map_smul, monochromeFunctional_monochromeCycle, monochromeFunctional_tmul, one_mul,
        smul_eq_mul, mul_one])
  have e : extendedMap (RatFunInt 1) f ((1 : RatFunInt 1) ⊗ₜ[SymPoly 1 ℤ] x) =
      (1 : RatFunInt 1) ⊗ₜ[SymPoly 1 ℤ] f x := LinearMap.baseChange_tmul ..
  rw [hx, map_smul] at e
  rw [monochromeValue, ← smul_eq_mul, ← map_smul, e, monochromeFunctional_tmul, one_mul]

include hD hD' in
/-- A map with a power of the value of a sphere multiplies constant terms by its sign. -/
theorem constantTerm_chainPoly_map {d p : ℤ} {F : GradedChainMap 1 D D' d}
    (hF : IsRootNormal p F) (x : D.Chain 1 ℤ 0) :
    constantTerm (chainPoly hD' (F.toFun 0 x)) =
      (Int.negOnePow p : ℤ) * constantTerm (chainPoly hD x) := by
  have hp : ((-1 : RatFunInt 1) ^ p) = toFraction ((Int.negOnePow p : ℤ) : MvPolynomial (Fin 1) ℤ) := by
    rw [map_intCast, Int.cast_negOnePow]
  have h : (chainPoly hD' (F.toFun 0 x)).1 =
      ((Int.negOnePow p : ℤ) : MvPolynomial (Fin 1) ℤ) * (chainPoly hD x).1 := by
    refine IsFractionRing.injective (MvPolynomial (Fin 1) ℤ) (RatFunInt 1) ?_
    show toFraction _ = toFraction _
    have n' := rootGauge_ne_zero (FloerLinks.RootValue.isFillable_monochrome (N := 1) hD' 0)
    rw [map_mul, algebraMap_chainPoly, algebraMap_chainPoly, ← hp, rootRatio_apply,
      rootRatio_apply, rootValue_map hD, hF hD 0, rootFactor, sphereRoot_eq]
    field_simp
  show MvPolynomial.constantCoeff (chainPoly hD' (F.toFun 0 x)).1 =
    _ * MvPolynomial.constantCoeff (chainPoly hD x).1
  rw [h, map_mul, map_intCast]
  rfl

include hD hD' in
set_option maxHeartbeats 1000000 in
/-- **The map on classes multiplies by the sign.** -/
theorem homValue_homologyMap {d p : ℤ} {F : GradedChainMap 1 D D' d} (hF : IsRootNormal p F)
    (z : KhR 1 k D) :
    homValue k hD' (F.homologyMap k z) = ((Int.negOnePow p : ℤ) : k) * homValue k hD z := by
  have hchain : ∀ c : D.SpecialChain 1 ℤ k 0,
      chainValue k hD' (F.specialMap k 0 c) =
        ((Int.negOnePow p : ℤ) : k) * chainValue k hD c := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, mul_add]
    | tmul a y =>
      induction y using Submodule.Quotient.induction_on with
      | _ x =>
        rw [GradedChainMap.specialMap_tmul_mk, chainValue_tmul, chainValue_tmul,
          constantTerm_chainPoly_map hD hD' hF, Int.cast_mul, mul_assoc]
  suffices h : (homValue k hD').comp (F.homologyMap k) =
      ((Int.negOnePow p : ℤ) : k) • homValue k hD from LinearMap.congr_fun h z
  refine KhR.ext_mk fun i j c => ?_
  rw [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, GradedChainMap.homologyMap_class]
  rcases eq_or_ne i 0 with rfl | hi
  · rw [homValue_lof hD' (j + d), homValue_lof hD j c]
    exact hchain c.1
  · have h₁ : Subsingleton (D.specialHomology 1 ℤ k i j : Type) :=
      subsingleton_specialHomology hD (p := (i, j)) fun h => hi (congrArg Prod.fst h)
    have h₂ : Subsingleton (D'.specialHomology 1 ℤ k i (j + d) : Type) :=
      subsingleton_specialHomology hD' (p := (i, j + d)) fun h => hi (congrArg Prod.fst h)
    refine Eq.trans ((congrArg (fun z => homValue k hD' (KhR.of 1 k D' i (j + d) z))
      (h₂.elim _ 0)).trans ?_)
      (congrArg (fun z => _ * homValue k hD (KhR.of 1 k D i j z)) (h₁.elim 0 _))
    rw [map_zero, map_zero, map_zero, map_zero, mul_zero]

end KhovanovStudies.LasagnaOne

end
