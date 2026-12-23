import Canon.Lemmas.DerivedGeometry.SingularityDeformation.ShiftMap
import Canon.Lemmas.DerivedGeometry.SingularSupport.ClassPairing
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties

/-!
# Tests of degree one at a point of a semifree algebra

Let `R` be semifree with differentials of amplitude `[0, 1]` and `ev : H₀(R) → K` a point.  A
derivation of degree one over the point with values in a `K`-module, killing the boundaries, is
a combination of values of classes of degree two with vectors up to a null one, and a null
combination pairs to zero with every function on the classes that is semilinear over `ev`.

## Main definitions and results

* `LanglandsSpectral.pointDerivation`: the derivation with given values on the generators;
* `LanglandsSpectral.exists_combinedValue_add_null`: classes span;
* `LanglandsSpectral.sum_mul_eq_zero_of_null`: null combinations pair to zero.
-/

universe u

open CategoryTheory CommDGAlgCat DerivedGeometry DerivedGeometry.DG DerivedGeometry.DGModule
  DerivedGeometry.FreeGenerators

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k} (G : FreeGenerators R)
  {K : Type u} [CommRing K] [Algebra k K] (ev : R.zeroHomology →ₐ[k] K)
  {V : Type u} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]

/-- The semilinear extension over the point of values on the generators. -/
def pointCombination (u : G.Index → V) : G.LinearModule →ₛₗ[ev.toRingHom] V :=
  (Finsupp.linearCombination K u).comp (Amplitude.push ev.toRingHom)

omit [Algebra ℚ k] [Module k V] [IsScalarTower k K V] in
/-- The extension on a single generator. -/
theorem pointCombination_single (u : G.Index → V) (i : G.Index) (c : R.zeroHomology) :
    pointCombination G ev u (Finsupp.single i c) = ev c • u i := by
  rw [pointCombination, LinearMap.comp_apply, Amplitude.push_single,
    Finsupp.linearCombination_single]
  rfl

omit [Algebra ℚ k] [Module k V] [IsScalarTower k K V] in
/-- It only sees the values where the chain is supported. -/
theorem pointCombination_eq_zero {u : G.Index → V} {z : G.LinearModule}
    (h : ∀ i, z i ≠ 0 → u i = 0) : pointCombination G ev u z = 0 := by
  rw [← z.sum_single, map_finsuppSum]
  refine Finset.sum_eq_zero fun i hi => ?_
  show pointCombination G ev u (Finsupp.single i (z i)) = 0
  rw [pointCombination_single, h i (Finsupp.mem_support_iff.1 hi), smul_zero]

/-- The derivation over the point with given values on the generators. -/
def pointDerivation (u : G.Index → V) : R.obj.carrier →ₗ[k] V where
  toFun x := pointCombination G ev u (G.linearPart x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' c x := by
    rw [map_smul, ← algebraMap_smul R.zeroHomology c (G.linearPart x), map_smulₛₗ,
      RingHom.id_apply]
    show ev (algebraMap k _ c) • _ = _
    rw [AlgHom.commutes, algebraMap_smul]

/-- The derivation takes the given value on each generator. -/
theorem pointDerivation_gen (u : G.Index → V) (i : G.Index) :
    pointDerivation G ev u (G.gen i) = u i := by
  show pointCombination G ev u (G.linearPart (G.gen i)) = _
  rw [G.linearPart_gen, pointCombination_single, map_one, one_smul]

/-- A derivation over the point is the one of its values on the generators. -/
theorem eq_pointDerivation {h : R.obj.carrier →ₗ[k] V} {n : ℤ}
    (hh : IsDerivationInto (fromGround R) (G.pointEval ev) h n) (x : R.obj.carrier) :
    h x = pointCombination G ev (fun i => h (G.gen i)) (G.linearPart x) := by
  induction x using G.induction_on with
  | hone =>
    have h₁ := hh.leibniz 1 1
    rw [one_mul, map_one (G.pointEval ev), one_smul] at h₁
    rw [left_eq_add.1 h₁, G.linearPart_one, map_zero]
  | hzero => rw [map_zero, map_zero, LinearMap.map_zero]
  | hadd a b ha hb => rw [map_add, map_add, LinearMap.map_add, ha, hb]
  | hsmul c a ha =>
    rw [map_smul, map_smul, ← algebraMap_smul R.zeroHomology c (G.linearPart a), map_smulₛₗ, ha]
    show c • _ = ev (algebraMap k _ c) • _
    rw [AlgHom.commutes, algebraMap_smul]
  | hgen i a ha =>
    rw [hh.leibniz, G.linearPart_mul, map_add, map_smulₛₗ, map_smulₛₗ, G.linearPart_gen,
      pointCombination_single, map_one, one_smul, ha]
    rfl

/-- Values supported on the generators of degree `n` give a derivation of degree `n`. -/
theorem isDerivationInto_pointDerivation {u : G.Index → V} {n : ℤ}
    (hu : ∀ i, (G.degree i : ℤ) ≠ n → u i = 0) :
    IsDerivationInto (fromGround R) (G.pointEval ev) (pointDerivation G ev u) n := by
  refine ⟨fun m hm x hx => pointCombination_eq_zero G ev fun i hi => hu i fun hn =>
    hi (G.linearPart_apply_eq_zero hx (by omega)), fun r => ?_, fun a b => ?_⟩
  · obtain ⟨c, rfl⟩ : ∃ c : k, algebraMap k (groundAlgebra k).obj.carrier c = r := ⟨r, rfl⟩
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul]
    show c • pointCombination G ev u (G.linearPart 1) = 0
    rw [G.linearPart_one, map_zero, smul_zero]
  · show pointCombination G ev u (G.linearPart (a * b)) = _
    rw [G.linearPart_mul, map_add, map_smulₛₗ, map_smulₛₗ]
    rfl

/-- A derivation of degree one is null if on the generators of degree one it comes from degree
zero. -/
theorem eq_pointDerivation_d {D : R.obj.carrier →ₗ[k] V}
    (hD : IsDerivationInto (fromGround R) (G.pointEval ev) D 1) {u : G.Index → V}
    (hu : ∀ i, (G.degree i : ℤ) ≠ 0 → u i = 0)
    (h : ∀ i, G.degree i = 1 → D (G.gen i) =
      pointCombination G ev u (G.linearPart (R.obj.d (G.gen i)))) (x : R.obj.carrier) :
    D x = pointDerivation G ev u (R.obj.d x) := by
  show D x = pointCombination G ev u (G.linearPart (R.obj.d x))
  rw [eq_pointDerivation G ev hD, G.linearPart_d, ← (G.linearPart x).sum_single]
  simp only [map_finsuppSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show pointCombination G ev _ (Finsupp.single i _) =
    pointCombination G ev u (G.linearD (Finsupp.single i _))
  rw [pointCombination_single, G.linearD_single, map_smulₛₗ]
  by_cases hi : G.degree i = 1
  · exact congrArg _ (h i hi)
  · rw [hD.eq_zero_of_ne _ (by omega) _ (G.gen_mem i),
      pointCombination_eq_zero G ev (u := u) fun j hj => hu j fun h0 =>
        hj (G.linearPart_apply_eq_zero (R.obj.d_mem (G.gen_mem i)) (by omega)), smul_zero,
      smul_zero]

omit [Algebra ℚ k] in
/-- The value of a cycle at a generator. -/
theorem pointValue_gen (f : homCycles (differentials R) (DGModule.self R.obj) (-1))
    (i : G.Index) : G.pointValue ev f (G.gen i) = ev (classValue G G f.1 i) := by
  rw [pointValue_apply, derivationOfCycle_apply]
  rfl

variable [IsNoetherianRing R.zeroHomology] {n : ℕ} {x : Fin n → R.zeroCycles}
  (hx : Function.Surjective (Presentation.classMap x))
  (hexact : Amplitude.IsExactAfterTensor G) (hfin : Amplitude.IsFiniteDegreeOne G)

include hx hexact hfin in
/-- **Classes of degree two span the tests of degree one at a point.** -/
theorem exists_combinedValue_add_null {D : R.obj.carrier →ₗ[k] V}
    (hD : IsDerivationInto (fromGround R) (G.pointEval ev) D 1)
    (hDd : ∀ a, D (R.obj.d a) = 0) :
    ∃ (m : ℕ) (f : Fin m → homCycles (differentials R) (DGModule.self R.obj) (-1))
      (v : Fin m → V) (h : R.obj.carrier →ₗ[k] V),
      IsDerivationInto (fromGround R) (G.pointEval ev) h 0 ∧
        ∀ a, D a = G.combinedValue ev f v a + h (R.obj.d a) := by
  classical
  obtain ⟨m, q, C, hC, hCq⟩ := Amplitude.exists_pairClasses_expansion G x hx hexact hfin
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (Amplitude.pairDiff G x) LinearMap.id
    (Amplitude.surjective_pairDiff G x hx)
  have hcontract := Amplitude.exists_contraction G x hx hexact hfin
  let P : G.linearPiece 1 × (Fin n → R.zeroHomology) →ₗ[R.zeroHomology]
      LinearMap.ker (Amplitude.pairDiff G x) :=
    (LinearMap.id - σ.comp (Amplitude.pairDiff G x)).codRestrict _ fun w => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply,
        LinearMap.id_apply, ← LinearMap.comp_apply, hσ, LinearMap.id_apply, sub_self]
  let T : Fin m → Module.Dual R.zeroHomology (G.linearPiece 1) := fun j =>
    (C j).comp (P.comp (LinearMap.inl R.zeroHomology _ _))
  have hT : ∀ j η, T j (G.linearDiff 1 η) = 0 := fun j η => by
    have hP : P (G.linearDiff 1 η, 0) = Amplitude.pairBoundary G x η := Subtype.ext (by
      show (G.linearDiff 1 η, (0 : Fin n → R.zeroHomology)) -
        σ (Amplitude.pairDiff G x (G.linearDiff 1 η, 0)) = _
      rw [show Amplitude.pairDiff G x (G.linearDiff 1 η, 0) = 0 from
        (Amplitude.pairBoundary G x η).2, map_zero, sub_zero]
      rfl)
    show C j (P (G.linearDiff 1 η, 0)) = 0
    rw [hP, hC]
  choose g hg using fun j => exists_homCycles_classValue G G (𝟙 R) hexact hcontract
    (generatorValues G (T j)) (fun i hi => dif_neg hi) fun i hi => by
      rw [evalValues_id, show G.linearPart (R.obj.d (G.gen i)) =
        (G.linearDiff 1 ⟨_, single_mem_linearPiece G hi⟩).1 by
          rw [coe_linearDiff, G.linearD_single, one_smul],
        linearCombination_generatorValues G (T j) (Subtype.prop _)]
      exact hT j _
  let f : Fin m → homCycles (differentials R) (DGModule.self R.obj) (-1) := fun j =>
    ⟨(g j).1, (g j).2⟩
  -- values of `D` on chains of degree one, and on those that lift degree zero
  let Φ : G.linearPiece 1 × (Fin n → R.zeroHomology) →ₛₗ[ev.toRingHom] V :=
    (pointCombination G ev fun i => D (G.gen i)).comp
      ((G.linearPiece 1).subtype.comp (LinearMap.fst _ _ _))
  let v : Fin m → V := fun j => Φ (q j).1
  let θ : G.linearPiece 0 →ₛₗ[ev.toRingHom] V := Φ.comp σ
  let u : G.Index → V := fun i =>
    if hi : G.degree i = 0 then θ ⟨_, single_mem_linearPiece G hi⟩ else 0
  have hu : ∀ i, (G.degree i : ℤ) ≠ 0 → u i = 0 := fun i hi => dif_neg (by omega)
  have hθ : ∀ w : G.linearPiece 0, pointCombination G ev u w.1 = θ w := fun w => by
    let res : G.LinearModule →ₗ[R.zeroHomology] G.linearPiece 0 :=
      Finsupp.restrictDom R.zeroHomology R.zeroHomology {i | G.degree i = 0}
    have hres : ∀ z : G.linearPiece 0, res z.1 = z :=
      LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype {i | G.degree i = 0})
    rw [← hres w, ← LinearMap.comp_apply θ res, hres w, ← w.1.sum_single]
    simp only [map_finsuppSum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : G.degree i = 0 := by_contra fun h =>
      Finsupp.mem_support_iff.1 hi ((G.mem_linearPiece).1 w.2 i h)
    show pointCombination G ev u (Finsupp.single i (w.1 i)) =
      (θ.comp res) (Finsupp.single i (w.1 i))
    rw [pointCombination_single, ← Finsupp.smul_single_one i (w.1 i), map_smulₛₗ,
      show u i = θ ⟨_, single_mem_linearPiece G hi⟩ from dif_pos hi]
    exact congrArg (fun y => ev (w.1 i) • θ y) (hres ⟨_, single_mem_linearPiece G hi⟩).symm
  have hb : ∀ η, Φ (Amplitude.pairBoundary G x η).1 = 0 := fun η => by
    show pointCombination G ev _ (G.linearDiff 1 η).1 = 0
    rw [coe_linearDiff, ← (η.1).sum_single]
    simp only [map_finsuppSum]
    refine Finset.sum_eq_zero fun i _ => ?_
    show pointCombination G ev _ (G.linearD (Finsupp.single i _)) = 0
    rw [G.linearD_single, map_smulₛₗ, ← eq_pointDerivation G ev hD, hDd, smul_zero]
  refine ⟨m, f, v, pointDerivation G ev u, isDerivationInto_pointDerivation G ev hu, fun a => ?_⟩
  have hc := G.isDerivationInto_combinedValue ev f v
  rw [← sub_eq_iff_eq_add']
  refine eq_pointDerivation_d G ev (D := D - G.combinedValue ev f v)
    ⟨fun l hl y hy => by simp [hD.eq_zero_of_ne l hl y hy, hc.eq_zero_of_ne l hl y hy],
      fun r => by simp [hD.map_image r, hc.map_image r],
      fun a b => by simp [hD.leibniz, hc.leibniz, smul_sub]; abel⟩ hu (fun i hi => ?_) a
  let z : G.linearPiece 1 := ⟨Finsupp.single i 1, single_mem_linearPiece G hi⟩
  obtain ⟨η, hη⟩ := hCq (P (z, 0))
  have hdz : Amplitude.pairDiff G x (z, 0) = G.linearDiff 0 z := Subtype.ext (by
    simp [Amplitude.coe_pairDiff, coe_linearDiff])
  have hl : (P (z, 0)).1 = (z, 0) - σ (G.linearDiff 0 z) := by
    rw [← hdz]
    rfl
  have h0 := congrArg (fun w : LinearMap.ker (Amplitude.pairDiff G x) => Φ w.1) hη
  simp only [hl, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, map_add, map_sum,
    map_smulₛₗ, map_sub, hb, zero_add] at h0
  have hzD : Φ (z, 0) = D (G.gen i) :=
    (pointCombination_single G ev _ i 1).trans (by rw [map_one, one_smul])
  have hd : G.linearPart (R.obj.d (G.gen i)) = (G.linearDiff 0 z).1 := by
    rw [coe_linearDiff, G.linearD_single, one_smul]
  rw [LinearMap.sub_apply, combinedValue_apply, hd, hθ, sub_eq_iff_eq_add,
    ← hzD, ← sub_eq_iff_eq_add']
  refine h0.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [pointValue_gen, show classValue G G (f j).1 i = generatorValues G (T j) i from
    congrFun (hg j) i, generatorValues, dif_pos hi]
  rfl

/-- The point as a map of dg algebras. -/
def pointHom : R ⟶ CommDGAlgCat.ofAlgebra k K :=
  ObjectProperty.homMk
    { toAlgHom := G.pointEval ev
      map_mem := fun {l a} ha => by
        rcases eq_or_ne l 0 with rfl | hl
        · exact CommDGAlgCat.mem_degreeZeroDeg_zero _
        · show ev (G.classZero a) ∈ CommDGAlgCat.degreeZeroDeg k K l
          rw [G.classZero_of_ne hl ha, map_zero]
          exact zero_mem _
      map_d := fun a => (congrArg ev (G.classZero_d a)).trans (map_zero ev) }

omit [Algebra ℚ k] [IsNoetherianRing R.zeroHomology] in
/-- On classes the point as a map of dg algebras is the point. -/
theorem zeroHomologyOfAlgebraEquiv_pointHom (c : R.zeroHomology) :
    zeroHomologyOfAlgebraEquiv k K (mapZeroHomology (pointHom G ev) c) = ev c := by
  obtain ⟨a, rfl⟩ := toZeroHomology_surjective c
  rw [show mapZeroHomology (pointHom G ev) (R.toZeroHomology a) =
      (CommDGAlgCat.ofAlgebra k K).toZeroHomology (zeroCyclesMap (pointHom G ev) a) from rfl,
    ← classZero_cycle G a]
  rfl

include hx hexact hfin in
/-- **Null combinations pair to zero.** -/
theorem sum_mul_eq_zero_of_null [Fact (IsSemifree R)] {ι : Type*} [Fintype ι]
    (f : ι → homCycles (differentials R) (DGModule.self R.obj) (-1)) (b : ι → K)
    {h : R.obj.carrier →ₗ[k] K} {l : ℤ}
    (hh : IsDerivationInto (fromGround R) (G.pointEval ev) h l)
    (hnull : ∀ i, G.degree i = 1 →
      G.combinedValue ev f b (G.gen i) = h (R.obj.d (G.gen i)))
    (Λ : DegreeTwoClass R →+ K) (hΛ : ∀ c ξ, Λ (c • ξ) = ev c * Λ ξ) :
    ∑ r, b r * Λ (homClass (f r)) = 0 := by
  let e := zeroHomologyOfAlgebraEquiv k K
  have he : ∀ (φ : G.Index → (CommDGAlgCat.ofAlgebra k K).zeroHomology) (z : G.LinearModule),
      e (evalValues G (pointHom G ev) φ z) = pointCombination G ev (fun i => e (φ i)) z :=
    fun φ z => by
      induction z using Finsupp.induction_linear with
      | zero => rw [LinearMap.map_zero, LinearMap.map_zero, map_zero]
      | add p q hp hq => rw [LinearMap.map_add, LinearMap.map_add, map_add, hp, hq]
      | single i c =>
        rw [evalValues_single, pointCombination_single, map_mul,
          zeroHomologyOfAlgebraEquiv_pointHom, smul_eq_mul]
  have key := sum_mul_eq_zero_of_values_trivial G hx hexact hfin (pointHom G ev)
    e.toRingEquiv.toRingHom Λ
    (fun c ξ => (hΛ c ξ).trans (congrArg (· * Λ ξ) (zeroHomologyOfAlgebraEquiv_pointHom G ev
        c).symm))
    (fun r => e.symm (b r)) f (fun i => e.symm (h (G.gen i))) fun i hi => e.injective (by
      rw [map_sum, he]
      simp only [AlgEquiv.apply_symm_apply]
      rw [← eq_pointDerivation G ev hh, ← hnull i hi, combinedValue_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, AlgEquiv.apply_symm_apply, zeroHomologyOfAlgebraEquiv_pointHom, pointValue_gen,
        smul_eq_mul, mul_comm])
  simpa using key

end LanglandsSpectral

end
