/-
The localisation theorem in equivariant cohomology.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.Localisation.OpenCover
import Canon.Lemmas.GromovWitten.VirtualClass.FixedPullback
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Agreement

/-!
# The localisation theorem

The multiplicative group acts on a space `P`.  The value of an equivariant class on the fixed points
is a polynomial over their cohomology.  Let the fixed points have a finite cover by disjoint
invariant open sets that contract to fixed points, and let a power of the parameter vanish on the
other points.  After the localisation at the parameter the value is an isomorphism.

## Main definitions

* `GromovWitten.fixedValue`: the value of equivariant classes on the fixed points.
* `GromovWitten.ContractsToFixedPoints`: spaces that contract to their fixed points.

## Main results

* `GromovWitten.ContractsToFixedPoints.bijective_fixedValue`: the value is an isomorphism if the
  space contracts to its fixed points.
* `GromovWitten.mul_pow_eq_zero_of_fixedValue`: a power of the parameter kills the classes with
  value zero.
* `GromovWitten.exists_fixedValue_eq_mul_pow`: the multiples of a power of the parameter are values.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli Polynomial
open MulAction

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

section

variable (P : Type) [TopologicalSpace P] [MulAction (Unit → ℂˣ) P]

/-- The value of equivariant classes on the fixed points. -/
def fixedValue : ComplexCohomology (HomotopyQuotient Unit P) →ₐ[ℂ]
    (ComplexCohomology (fixedPoints (Unit → ℂˣ) P))[X] :=
  fixedPullback ⟨Subtype.val, continuous_subtype_val⟩ fun t y => y.2 t

/-- The space **contracts to its fixed points** by equivariant maps. -/
def ContractsToFixedPoints : Prop :=
  ∃ H : C(unitInterval × P, P), (∀ s (t : Unit → ℂˣ) x, H (s, t • x) = t • H (s, x)) ∧
    (∀ x, H (0, x) ∈ fixedPoints (Unit → ℂˣ) P) ∧ ∀ x, H (1, x) = x

end

variable {P : Type} [TopologicalSpace P] [MulAction (Unit → ℂˣ) P]

variable (P) in
/-- The points that are not fixed. -/
def movedPoints : SubMulAction (Unit → ℂˣ) P where
  carrier := (fixedPoints (Unit → ℂˣ) P)ᶜ
  smul_mem' t x hx h := hx fun s => smul_left_cancel t ((smul_comm t s x).trans (h s))

/-! ### Invariant subsets -/

/-- The fixed points of an invariant subset are fixed points. -/
private def toFixedPoints (N : SubMulAction (Unit → ℂˣ) P) :
    C(fixedPoints (Unit → ℂˣ) N, fixedPoints (Unit → ℂˣ) P) :=
  ⟨fun y => ⟨y.1.1, fun t => congrArg Subtype.val (y.2 t)⟩, by fun_prop⟩

/-- The value on the fixed points of an invariant subset. -/
private theorem fixedValue_subInclusion (N : SubMulAction (Unit → ℂˣ) P)
    (x : ComplexCohomology (HomotopyQuotient Unit P)) :
    fixedValue N (ComplexCohomology.pullback (homotopyQuotientMap id (subInclusion N)
      (subInclusion_smul N)) x) =
        (fixedValue P x).map (ComplexCohomology.pullback (toFixedPoints N)).toRingHom := by
  rw [fixedValue, fixedPullback_pullback]
  exact fixedPullback_comp (⟨Subtype.val, continuous_subtype_val⟩ :
    C(fixedPoints (Unit → ℂˣ) P, P)) (fun t y => y.2 t) (toFixedPoints N) x

/-- The part of the homotopy quotient that belongs to an invariant subset. -/
private def borelPart (N : SubMulAction (Unit → ℂˣ) P) : Set (HomotopyQuotient Unit P) :=
  range (homotopyQuotientMap id (subInclusion N) (subInclusion_smul N))

private theorem mem_borelPart {N : SubMulAction (Unit → ℂˣ) P} {p : P × (Unit → NonzeroSeq)} :
    toHomotopyQuotient p ∈ borelPart N ↔ p.1 ∈ N := by
  refine ⟨?_, fun h => ⟨toHomotopyQuotient (⟨p.1, h⟩, p.2), rfl⟩⟩
  rintro ⟨z, hz⟩
  obtain ⟨q, rfl⟩ := Quotient.mk_surjective z
  obtain ⟨t, ht⟩ := toOrbitSpace_eq_iff.1 (show toHomotopyQuotient (q.1.1, q.2) =
    toHomotopyQuotient p from hz)
  have h1 : t.1 • p.1 = q.1.1 := congrArg Prod.fst ht
  exact (N.smul_mem_iff' t.1).1 (h1 ▸ q.1.2)

private theorem isEmbedding_toFixedPoints (N : SubMulAction (Unit → ℂˣ) P) :
    IsEmbedding (toFixedPoints N) := by
  have h : IsEmbedding fun y : fixedPoints (Unit → ℂˣ) N => y.1.1 :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  exact .of_comp (toFixedPoints N).continuous continuous_subtype_val h

private theorem range_toFixedPoints (N : SubMulAction (Unit → ℂˣ) P) :
    range (toFixedPoints N) = Subtype.val ⁻¹' (N : Set P) := by
  refine subset_antisymm (range_subset_iff.2 fun y => y.1.2) fun y hy => ?_
  exact ⟨⟨⟨y.1, hy⟩, fun t => Subtype.ext (y.2 t)⟩, rfl⟩

section

variable {ι : Type} {N : ι → SubMulAction (Unit → ℂˣ) P}
  (hF : ∀ x ∈ fixedPoints (Unit → ℂˣ) P, ∃! i, x ∈ N i)

include hF in
private theorem union_borelPart :
    borelPart (movedPoints P) ∪ ⋃ i, borelPart (N i) = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
  by_cases h : p.1 ∈ fixedPoints (Unit → ℂˣ) P
  · obtain ⟨i, hi, -⟩ := hF _ h
    exact .inr (mem_iUnion.2 ⟨i, mem_borelPart.2 hi⟩)
  · exact .inl (mem_borelPart.2 h)

include hF in
private theorem inter_borelPart (i k : ι) (h : i ≠ k) :
    borelPart (N i) ∩ borelPart (N k) ⊆ borelPart (movedPoints P) := by
  rintro z ⟨hi, hk⟩
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
  exact mem_borelPart.2 fun hp => h ((hF _ hp).unique (mem_borelPart.1 hi) (mem_borelPart.1 hk))

include hF in
/-- A class of the fixed points that vanishes on all parts. -/
private theorem eq_zero_of_toFixedPoints [Fintype ι] (hN : ∀ i, IsOpen (N i : Set P))
    {c : ComplexCohomology (fixedPoints (Unit → ℂˣ) P)}
    (h : ∀ i, ComplexCohomology.pullback (toFixedPoints (N i)) c = 0) : c = 0 := by
  have h1 := mul_pow_eq_zero_of_restrictClass (U := fun i => range (toFixedPoints (N i))) (W := ∅)
    (fun i => range_toFixedPoints (N i) ▸ (hN i).preimage continuous_subtype_val) isOpen_empty
    (eq_univ_of_forall fun y => ?_) (fun i k hik => ?_) Even.zero isPureDegree_one
    (StableMappingClass.ComplexCohomology.pullback_restrict_eq_zero_of_eq_empty rfl 1)
    fun i => (pullback_restrict_range_eq_zero_iff (isEmbedding_toFixedPoints _)).2 (h i)
  · rwa [one_pow, mul_one] at h1
  · obtain ⟨i, hi, -⟩ := hF _ y.2
    exact .inr (mem_iUnion.2 ⟨i, (range_toFixedPoints (N i)).superset hi⟩)
  · rintro y ⟨hi, hk⟩
    exact hik ((hF _ y.2).unique ((range_toFixedPoints (N i)).subset hi)
      ((range_toFixedPoints (N k)).subset hk))

end

variable [ContinuousSMul (Unit → ℂˣ) P]

/-- **The equivariant cohomology of a space that contracts to its fixed points** consists of the
polynomials over the cohomology of the fixed points. -/
theorem ContractsToFixedPoints.bijective_fixedValue (h : ContractsToFixedPoints P) :
    Function.Bijective (fixedValue P) := by
  obtain ⟨H, hH, h0, h1⟩ := h
  let F := fixedPoints (Unit → ℂˣ) P
  let ρ : C(P, F) := ⟨fun x => ⟨H (0, x), h0 x⟩, (H.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hρ (t : Unit → ℂˣ) x : ρ (t • x) = ρ x := Subtype.ext ((hH 0 t x).trans (h0 x t))
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    let f : C(P, P) := ⟨fun x => H (0, x), H.continuous.comp (by fun_prop)⟩
    let K : f.Homotopy (.id P) := ⟨H, fun _ => rfl, h1⟩
    have h2 := singularCohomologyRingMap_eq_of_homotopic ℂ (homotopic_homotopyQuotientMap K hH
      (fun t x => hH 0 t x) fun _ _ => rfl)
    have h3 : homotopyQuotientMap id (.id P) (fun (_ : Unit → ℂˣ) _ => rfl) = .id _ :=
      homotopyQuotient_ext fun _ => rfl
    have h4 : homotopyQuotientMap id f (fun t x => hH 0 t x) = (borelInclusion
        (⟨Subtype.val, continuous_subtype_val⟩ : C(F, P)) fun t y => y.2 t).comp
          (homotopyQuotientMap id (toStill ρ) hρ) := homotopyQuotient_ext fun _ => rfl
    rw [h3, singularCohomologyRingMap_id, h4, singularCohomologyRingMap_comp] at h2
    rw [fixedValue, fixedPullback_apply, map_eq_zero_iff _ (toPolynomial F).injective] at ha
    have h5 := (DFunLike.congr_fun h2 a).symm
    rwa [AlgHom.comp_apply, ha, map_zero] at h5
  · intro f
    refine ⟨borelPullback ρ hρ f, ?_⟩
    let k : C(unitInterval × F, F) := ⟨fun p => ⟨H (p.1, p.2.1), fun t => (hH _ t _).symm.trans
      (congrArg (fun y => H (p.1, y)) (p.2.2 t))⟩,
        Continuous.subtype_mk (H.continuous.comp (by fun_prop)) _⟩
    let r : C(Still F, Still F) :=
      ⟨fun y => k (0, y), k.continuous.comp (Continuous.prodMk_right 0)⟩
    let K : r.Homotopy (.id (Still F)) :=
      { toFun := k
        continuous_toFun := k.continuous
        map_zero_left := fun _ => rfl
        map_one_left := fun y => Subtype.ext (h1 _) }
    have h2 := singularCohomologyRingMap_eq_of_homotopic ℂ (homotopic_homotopyQuotientMap K
      (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl)
    have h3 : homotopyQuotientMap id (.id (Still F)) (fun (_ : Unit → ℂˣ) _ => rfl) = .id _ :=
      homotopyQuotient_ext fun _ => rfl
    have h4 : homotopyQuotientMap id r (fun (_ : Unit → ℂˣ) _ => rfl) =
        (homotopyQuotientMap id (toStill ρ) hρ).comp (borelInclusion
          (⟨Subtype.val, continuous_subtype_val⟩ : C(F, P)) fun t y => y.2 t) :=
      homotopyQuotient_ext fun _ => rfl
    rw [h3, singularCohomologyRingMap_id, h4, singularCohomologyRingMap_comp] at h2
    have h5 := DFunLike.congr_fun h2 (ofPolynomial F f)
    rw [AlgHom.comp_apply] at h5
    rw [fixedValue, fixedPullback_apply, borelPullback_apply, h5]
    exact toPolynomial_ofPolynomial f

/-! ### The localisation theorem -/

variable (hW : IsOpen (movedPoints P : Set P)) {m : ℕ} (hm : borelParameter (movedPoints P) ^ m = 0)

include hW hm in
private theorem restrictClass_borelParameter_pow :
    restrictClass (borelPart (movedPoints P)) (borelParameter P ^ m) = 0 := by
  refine (pullback_restrict_range_eq_zero_iff (isOpenEmbedding_subInclusion _ hW).isEmbedding).2 ?_
  rw [map_pow, pullback_borelParameter, hm]

variable {ι : Type} [Fintype ι] {N : ι → SubMulAction (Unit → ℂˣ) P}
  (hN : ∀ i, IsOpen (N i : Set P)) (hF : ∀ x ∈ fixedPoints (Unit → ℂˣ) P, ∃! i, x ∈ N i)
  (hc : ∀ i, ContractsToFixedPoints (N i))

include hN hF hW hm hc in
/-- **The kernel** of the value on the fixed points: a power of the parameter kills it. -/
theorem mul_pow_eq_zero_of_fixedValue {x : ComplexCohomology (HomotopyQuotient Unit P)}
    (hx : fixedValue P x = 0) : x * borelParameter P ^ (m * (Fintype.card ι + 1)) = 0 := by
  rw [pow_mul]
  refine mul_pow_eq_zero_of_restrictClass (U := fun i => borelPart (N i))
    (fun i => (isOpenEmbedding_subInclusion _ (hN i)).isOpen_range)
    (isOpenEmbedding_subInclusion _ hW).isOpen_range (union_borelPart hF) (inter_borelPart hF)
    (even_two.mul_left m) (IsPureDegree.pow ⟨_, rfl⟩ m) (restrictClass_borelParameter_pow hW hm)
    fun i => (pullback_restrict_range_eq_zero_iff
      (isOpenEmbedding_subInclusion _ (hN i)).isEmbedding).2 ((hc i).bijective_fixedValue.1 ?_)
  rw [map_zero, fixedValue_subInclusion, hx, Polynomial.map_zero]

include hN hF hW hm hc in
/-- **The image** of the value on the fixed points contains the multiples of a power of the
parameter. -/
theorem exists_fixedValue_eq_mul_pow (f : (ComplexCohomology (fixedPoints (Unit → ℂˣ) P))[X]) :
    ∃ x, fixedValue P x = f * X ^ m := by
  choose a ha using fun i => (hc i).bijective_fixedValue.2
    (f.map (ComplexCohomology.pullback (toFixedPoints (N i))).toRingHom)
  let j (i : ι) := homotopyQuotientMap id (subInclusion (N i)) (subInclusion_smul (N i))
  have hj (i : ι) : IsOpenEmbedding (j i) := isOpenEmbedding_subInclusion _ (hN i)
  let e (i : ι) : C(HomotopyQuotient Unit (N i), range (j i)) := (hj i).isEmbedding.toHomeomorph
  choose b hb using fun i => (singularCohomologyRingMap_bijective ℂ
    (hj i).isEmbedding.toHomeomorph.toHomotopyEquiv).2 (a i)
  obtain ⟨x, hx⟩ := exists_restrictClass_eq_mul (U := fun i => range (j i))
    (fun i => (hj i).isOpen_range) (isOpenEmbedding_subInclusion _ hW).isOpen_range
    (union_borelPart hF) (inter_borelPart hF) (restrictClass_borelParameter_pow hW hm) b
  have hx' (i : ι) : ComplexCohomology.pullback (j i) x = a i * borelParameter (N i) ^ m := by
    have h1 (z) : ComplexCohomology.pullback (e i) (restrictClass (range (j i)) z) =
        ComplexCohomology.pullback (j i) z := singularCohomologyRingMap_map ℂ _ _ _
    have h2 : ComplexCohomology.pullback (e i) (b i) = a i := hb i
    have h3 := congrArg (ComplexCohomology.pullback (e i)) (hx i)
    rwa [map_mul, h1, h1, h2, map_pow, pullback_borelParameter] at h3
  refine ⟨x, sub_eq_zero.1 (Polynomial.ext fun n => eq_zero_of_toFixedPoints hF hN fun i => ?_)⟩
  have h1 := fixedValue_subInclusion (N i) x
  have h2 : fixedValue (N i) (borelParameter (N i)) = X := fixedPullback_borelParameter _ _
  rw [show ComplexCohomology.pullback (homotopyQuotientMap id (subInclusion (N i))
    (subInclusion_smul (N i))) x = _ from hx' i, map_mul, map_pow, ha, h2] at h1
  have h3 : (fixedValue P x - f * X ^ m).map
      (ComplexCohomology.pullback (toFixedPoints (N i))).toRingHom = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, ← h1, sub_self]
  exact (coeff_map _ n).symm.trans ((congrArg (coeff · n) h3).trans (coeff_zero n))

end GromovWitten
