/-
The localisation formula for a chart of an obstruction theory.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.Homology
import Canon.Lemmas.GromovWitten.Orbibundle.MovingEuler
import Canon.Lemmas.GromovWitten.Orbibundle.Unweighted
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Agreement

/-!
# The localisation formula for a chart

Let a chart of an obstruction theory describe all of a space `M`: its objects are the zeros of a
section of a bundle `O` over the total space of a bundle `E`, and they contract to the zero vectors,
which form an orbifold `B`.  Then the Euler classes of both bundles determine the class of the
chart.  Its value at `x` is the integral over `B` of the restriction of `x`, times the Euler class
of `O`, divided by that of `E`.

## Main results

* `GromovWitten.ObstructionChart.hasClass_iff_forall_mul_euler`: the localisation formula.
* `GromovWitten.ObstructionChart.existsUnique_hasClass`: there is exactly one class.
-/

open Set Topology AlgebraicTopology OpenCochains StableMappingClass.Recon StableMappingClass.Moduli
  Polynomial
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable {M B : Type} [TopologicalSpace M] [MulAction (Unit → ℂˣ) M] [TopologicalSpace B] {D : ℕ}
  {aut : M → ℕ} {chart : B → OrbifoldChart D B} {i : C(B, M)} {K : ObstructionChart aut chart i}
  {v : EquivariantHomology M}

namespace ObstructionChart

/-- Zeros of the section that contain with a vector its multiples by the numbers from `0` to `1`
contract to the zero vectors. -/
private theorem homotopic_of_unweighted
    (hK : ∀ r : unitInterval, ∀ x ∈ K.domain,
      K.deformations.unweighted.scale ((r : ℝ) : ℂ) x ∈ K.domain) :
    (K.borelZero.comp (K.action.borelProj.comp K.borelInclusion)).Homotopic (.id _) := by
  let K' : ObstructionChart aut chart i :=
    { K with
      weight := fun _ => 1
      deformations := K.deformations.unweighted
      action := K.action.unweighted }
  exact borelZero_comp_homotopic (K := K') hK K.action.act_unweighted_scale

/-- The objects as zeros of the section, when every object is exactly one zero. -/
private theorem exists_inverse (hM : Function.Bijective K.toSpace) (hp : K.power = 1) :
    ∃ γ : C(HomotopyQuotient Unit M, HomotopyQuotient Unit K.domain),
      γ.comp K.borelToSpace = .id _ ∧ K.borelToSpace.comp γ = .id _ ∧
        γ.comp (GromovWitten.borelInclusion i K.smul_apply) = K.borelZero := by
  let e := (Equiv.ofBijective K.toSpace hM).toHomeomorphOfContinuousOpen K.toSpace.continuous
    K.isOpenMap_toSpace
  have h1 (e : NonzeroSeq) : seqPow K.power e = e := hp ▸ Subtype.ext (pow_one e.1)
  have he (t : Unit → ℂˣ) (m : M) : e.symm (t • m) = t • e.symm m := by
    rw [e.symm_apply_eq]
    refine Eq.trans ?_ (K.toSpace_smul t _).symm
    rw [hp, pow_one]
    exact congrArg (t • ·) (e.apply_symm_apply m).symm
  refine ⟨homotopyQuotientMap id ⟨e.symm, e.symm.continuous⟩ he, homotopyQuotient_ext fun p => ?_,
    homotopyQuotient_ext fun p => ?_, homotopyQuotient_ext fun p => ?_⟩
  · exact congrArg toHomotopyQuotient
      (Prod.ext (e.symm_apply_apply p.1) (funext fun j => h1 (p.2 j)))
  · exact congrArg toHomotopyQuotient
      (Prod.ext (e.apply_symm_apply p.1) (funext fun j => h1 (p.2 j)))
  · exact congrArg (fun x => toHomotopyQuotient (P := K.domain) (x, p.2))
      ((congrArg e.symm (K.toSpace_zero p.1).symm).trans (e.symm_apply_apply _))

/-- **The equivariant classes** are the polynomials over the cohomology of the fixed points. -/
theorem bijective_fixedPullback (hM : Function.Bijective K.toSpace) (hp : K.power = 1)
    (hK : ∀ r : unitInterval, ∀ x ∈ K.domain,
      K.deformations.unweighted.scale ((r : ℝ) : ℂ) x ∈ K.domain) :
    Function.Bijective (fixedPullback i K.smul_apply) := by
  obtain ⟨γ, hγ, hγ', hi⟩ := exists_inverse hM hp
  have hi' : GromovWitten.borelInclusion i K.smul_apply = K.borelToSpace.comp K.borelZero := by
    rw [← hi, ← ContinuousMap.comp_assoc, hγ', ContinuousMap.id_comp]
  refine (toPolynomial B).bijective.comp (singularCohomologyRingMap_bijective ℂ
    ⟨GromovWitten.borelInclusion i K.smul_apply,
      (K.action.borelProj.comp K.borelInclusion).comp γ, ?_, ?_⟩)
  · have h : (K.action.borelProj.comp K.borelInclusion).comp
        (γ.comp (GromovWitten.borelInclusion i K.smul_apply)) = .id _ := by
      rw [hi, ContinuousMap.comp_assoc, K.borelInclusion_comp_borelZero,
        K.action.borelProj_comp_borelZero]
    exact h ▸ .refl _
  · have h := (ContinuousMap.Homotopic.refl K.borelToSpace).comp
      ((homotopic_of_unweighted hK).comp (.refl γ))
    rw [ContinuousMap.id_comp, hγ'] at h
    rw [hi']
    exact h

variable [CompactSpace B] [T2Space B] [Nonempty B] {weight : B → ℕ}
  {hB : IsOrbifoldAtlas weight chart} [T2Space M] [ContinuousSMul (Unit → ℂˣ) M]
  {c : ComplexCohomology (HomotopyQuotient Unit M) →ₗ[ℂ] ℂ[T;T⁻¹]}

/-- There is a class `θ` which restricts to the Euler class of the deformations, such that the
values at multiples of `θ` are integrals of multiples of the Euler class of the obstructions. -/
private theorem HasClass.exists_apply_mul (hc : K.HasClass hB c) (hM : Function.Bijective K.toSpace)
    (hp : K.power = 1)
    (hK : ∀ r : unitInterval, ∀ x ∈ K.domain,
      K.deformations.unweighted.scale ((r : ℝ) : ℂ) x ∈ K.domain) :
    ∃ θ : ComplexCohomology (HomotopyQuotient Unit M),
      fixedPullback i K.smul_apply θ = K.action.euler ∧
        ∀ x, c (x * θ) = ((K.degree : ℂ)⁻¹ • coeffForm hB.integral
          (fixedPullback i K.smul_apply x * K.obstructionAction.euler)).toLaurent := by
  obtain ⟨γ, hγ, hγ', hi⟩ := exists_inverse hM hp
  let θ := singularCocycleMap ℂ ℂ (2 * K.rank) (K.borelInclusion.comp γ)
    ⟨K.action.thomCochain, K.action.thomCochain_mem.2⟩
  have hθ : fixedPullback i K.smul_apply (ComplexCohomology.of _ (Submodule.Quotient.mk θ)) =
      K.action.euler := by
    refine congrArg (toPolynomial B) ((pullback_of _ _ _).trans (congrArg (ComplexCohomology.of _)
      ((singularCohomologyB.map_mk ..).trans (singularCohomologyB.mk_eq_mk_iff.2
        (mem_of_eq_of_mem (sub_eq_zero.2 ?_) (Submodule.zero_mem _))))))
    have h := LinearMap.congr_fun (singularCochainMap_comp ℂ ℂ (2 * K.rank)
      (K.borelInclusion.comp γ) (GromovWitten.borelInclusion i K.smul_apply)) K.action.thomCochain
    rw [ContinuousMap.comp_assoc, hi, K.borelInclusion_comp_borelZero] at h
    exact h.symm
  refine ⟨_, hθ, fun x => ?_⟩
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp [add_mul, map_add, hx, hy]
  | of k x =>
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨u, hu, hu'⟩ := exists_of_mul_of_mk rfl x θ
    refine (congrArg c hu').trans ?_
    -- `β` is the class of the deformations with the restriction of `x`, and `w = β τ`
    let α := singularCocycleMap ℂ ℂ k K.borelToSpace x
    let β := singularCocycleMap ℂ ℂ k K.action.borelProj (singularCocycleMap ℂ ℂ k K.borelZero α)
    let w := cochainCupAux (LinearMap.mul ℂ ℂ) k (2 * K.rank) (k + 2 * K.rank) β.1
      K.action.thomCochain
    have hS : IsOpen (range K.action.borelZero)ᶜ := K.action.isOpen_compl_borelZero
    have hN : K.nonzeros ⊆ (range K.action.borelZero)ᶜ := by
      rw [nonzeros, preimage_compl, compl_subset_compl, ← K.borelMap_comp_borelZero]
      exact fun _ ⟨b, hb⟩ => ⟨b, congrArg K.borelMap hb⟩
    have hw : w ∈ relativeCocycles ℂ _ ℂ (range K.action.borelZero)ᶜ (k + 2 * K.rank) :=
      cup_mem_relativeCocycles β.2 K.action.thomCochain_mem rfl
    have hwu : singularCochainMap ℂ ℂ (k + 2 * K.rank) K.borelInclusion w -
        singularCochainMap ℂ ℂ (k + 2 * K.rank) K.borelToSpace u.1 ∈ relativeCoboundaries ℂ _ ℂ
          (K.borelInclusion ⁻¹' (range K.action.borelZero)ᶜ) (k + 2 * K.rank) := by
      have h1 : singularCochainMap ℂ ℂ k K.borelInclusion β.1 - α.1 ∈
          relativeCoboundaries ℂ _ ℂ ∅ k := by
        have h : singularCochainMap ℂ ℂ k (K.borelZero.comp (K.action.borelProj.comp
            K.borelInclusion)) α.1 - singularCochainMap ℂ ℂ k (.id _) α.1 ∈
              relativeCoboundaries ℂ _ ℂ ∅ k :=
          mem_singularCoboundariesB_iff.1 (singularCohomologyB.mk_eq_mk_iff.1
            (singularCohomologyB.map_apply_eq_of_homotopic k (homotopic_of_unweighted hK)
              (Submodule.Quotient.mk α : singularCohomologyB ℂ _ ℂ k)))
        rwa [singularCochainMap_comp, singularCochainMap_comp, singularCochainMap_id] at h
      have h2 := LinearMap.congr_fun (singularCochainMap_comp ℂ ℂ (2 * K.rank)
        (K.borelInclusion.comp γ) K.borelToSpace) K.action.thomCochain
      rw [ContinuousMap.comp_assoc, hγ, ContinuousMap.comp_id] at h2
      have h3 := mem_relativeCoboundaries_of_triad (cup_mem_triadCoboundaries_left h1
        (map_mem_relativeCocycles (mapsTo_preimage K.borelInclusion _) K.action.thomCochain_mem)
          rfl)
      rw [map_sub, LinearMap.sub_apply] at h3
      refine mem_of_eq_of_mem (congrArg₂ (· - ·) (singularCochainMap_cochainCupAux ..) ?_) h3
      rw [hu, singularCochainMap_cochainCupAux, h2]
      rfl
    have hu0 : u.1 ∈ relativeCochains ℂ _ ℂ (toHomotopyQuotient '' {p | p.1 ∉ range i})
        (k + 2 * K.rank) := by
      have h : MapsTo (K.borelInclusion.comp γ) (toHomotopyQuotient '' {p | p.1 ∉ range i})
          (range K.action.borelZero)ᶜ := fun z hz => by
        refine (preimage_borelToSpace (K := K)).subset (?_ : γ z ∈ _)
        rwa [mem_preimage, show K.borelToSpace (γ z) = z from DFunLike.congr_fun hγ' z]
      rw [hu]
      exact (cup_mem_relativeCocycles x.2
        (map_mem_relativeCocycles h K.action.thomCochain_mem) rfl).1
    obtain ⟨χ, hχ, hcup⟩ := exists_isCup hS (K.obstructionAction.isOpen_compl_borelZero.preimage
      (map_continuous K.borelMap)) (union_eq_left.2 hN) hw (map_mem_relativeCocycles
        (mapsTo_preimage K.borelMap _) K.obstructionAction.thomCochain_mem) rfl
    obtain ⟨b, hb⟩ := K.action.exists_cup (k := k + 2 * K.obstructionRank) (by omega) hχ
    have h := hcup.congr_right hb subset_rfl hN
    obtain ⟨p, hp1, hp2⟩ := hc.exists_polynomial (by omega) hu0 hS (union_eq_left.2 hN) hw hwu h
    have h3 := K.stretch_mul_euler (by omega) hw hwu h
    have h4 (f : (ComplexCohomology B)[X]) : stretch B K.power f = f :=
      Polynomial.ext fun j => (coeff_stretch ..).trans (by simp [hp])
    rw [h4, ← hu', map_mul, hθ, mul_assoc, (K.action.commute_euler _).eq.symm, ← mul_assoc] at h3
    rw [hp, Nat.cast_one, C_1, one_mul, comp_X,
      ← K.action.eq_of_mul_euler K.eq_zero_of_act h3] at hp2
    exact hp1.trans (congrArg _ hp2)

/-- **The localisation formula.**  Let the chart describe every object of `M`, and each as one zero
of the section, and let the zeros contain with a vector its multiples by the numbers from `0` to
`1`.  Let `e(E)` and `e(O)` be the Euler classes of the deformations and of the obstructions.  Then
`v` is the class of the chart if and only if its value at `x` is the integral of the quotient of
`x|_B e(O)` by `e(E)`. -/
theorem hasClass_iff_forall_mul_euler (hM : Function.Bijective K.toSpace) (hp : K.power = 1)
    (hK : ∀ r : unitInterval, ∀ x ∈ K.domain,
      K.deformations.unweighted.scale ((r : ℝ) : ℂ) x ∈ K.domain) :
    K.HasClass hB v.1 ↔ ∀ x b, fixedPullback i K.smul_apply x * K.obstructionAction.euler =
      b * K.action.euler → v x = ((K.degree : ℂ)⁻¹ • coeffForm hB.integral b).toLaurent := by
  constructor
  · intro h x b hxb
    obtain ⟨θ, hθ, hv⟩ := h.exists_apply_mul hM hp hK
    obtain ⟨N, a, ha⟩ := K.action.exists_pow_eq_mul_euler K.eq_zero_of_act
    have hi := bijective_fixedPullback hM hp hK
    obtain ⟨α, rfl⟩ := hi.2 a
    have h1 : x * α * θ = x * parameterClass M ^ N := hi.1 (by
      rw [map_mul, map_mul, hθ, mul_assoc, ← ha, map_mul, map_pow, parameterClass_eq,
        fixedPullback_borelParameter])
    have h2 := hv (x * α)
    rw [h1, map_mul (fixedPullback i K.smul_apply), mul_assoc,
      (K.obstructionAction.commute_euler _).eq, ← mul_assoc, hxb, mul_assoc,
      ← (K.action.commute_euler _).eq, ← ha, coeffForm_mul_X_pow, ← mul_smul_comm,
      map_mul toLaurent, toLaurent_X_pow] at h2
    exact (LaurentPolynomial.isUnit_T N).mul_left_cancel ((v.apply_mul_pow x N).symm.trans h2)
  · intro h k l x w b U S hkl _ hU hx _ _ hw hagree hcup
    have h1 := K.stretch_mul_euler hkl hw hagree hcup
    have h2 (f : (ComplexCohomology B)[X]) : stretch B K.power f = f :=
      Polynomial.ext fun j => (coeff_stretch ..).trans (by simp [hp])
    rw [h2] at h1
    exact ⟨_, h _ _ h1, by rw [hp, Nat.cast_one, C_1, one_mul, comp_X]⟩

/-- The localisation formula, if the Euler class of the obstructions is a multiple of that of the
deformations. -/
theorem hasClass_iff_of_mul_euler (hM : Function.Bijective K.toSpace) (hp : K.power = 1)
    (hK : ∀ r : unitInterval, ∀ x ∈ K.domain,
      K.deformations.unweighted.scale ((r : ℝ) : ℂ) x ∈ K.domain) {a : (ComplexCohomology B)[X]}
    (ha : a * K.action.euler = K.obstructionAction.euler) :
    K.HasClass hB v.1 ↔ ∀ x, v x = ((K.degree : ℂ)⁻¹ •
      coeffForm hB.integral (fixedPullback i K.smul_apply x * a)).toLaurent := by
  refine (hasClass_iff_forall_mul_euler hM hp hK).trans
    ⟨fun h x => h x _ (by rw [← ha, mul_assoc]), fun h x b hb => ?_⟩
  rw [← ha, ← mul_assoc] at hb
  rw [h, K.action.eq_of_mul_euler K.eq_zero_of_act hb]

/-- **There is exactly one class** of such a chart. -/
theorem existsUnique_hasClass (hM : Function.Bijective K.toSpace) (hp : K.power = 1)
    (hK : ∀ r : unitInterval, ∀ x ∈ K.domain,
      K.deformations.unweighted.scale ((r : ℝ) : ℂ) x ∈ K.domain) :
    ∃! v : EquivariantHomology M, K.HasClass hB v.1 := by
  obtain ⟨N, a, ha⟩ := K.action.exists_pow_eq_mul_euler K.eq_zero_of_act
  let L : ComplexCohomology (HomotopyQuotient Unit M) →ₗ[ℂ] ℂ[T;T⁻¹] :=
    LinearMap.mulLeft ℂ (LaurentPolynomial.T (-N)) ∘ₗ toLaurentAlg.toLinearMap ∘ₗ
      ((K.degree : ℂ)⁻¹ • coeffForm hB.integral) ∘ₗ LinearMap.mulRight ℂ
        (K.obstructionAction.euler * a) ∘ₗ (fixedPullback i K.smul_apply).toLinearMap
  have hL x : L x = LaurentPolynomial.T (-N) * ((K.degree : ℂ)⁻¹ • coeffForm hB.integral
      (fixedPullback i K.smul_apply x * (K.obstructionAction.euler * a))).toLaurent := rfl
  have hT : LaurentPolynomial.T (R := ℂ) (-N) * LaurentPolynomial.T N = 1 := by
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  refine ⟨⟨L, fun x => ?_⟩, (hasClass_iff_forall_mul_euler hM hp hK).2 fun x b hxb => ?_,
    fun v hv => ?_⟩
  · rw [hL, hL, map_mul (fixedPullback i K.smul_apply), parameterClass_eq,
      fixedPullback_borelParameter, mul_assoc, X_mul, ← mul_assoc, coeffForm_mul_X, ← mul_smul_comm,
      map_mul toLaurent, toLaurent_X, mul_left_comm]
  · refine (hL x).trans ?_
    rw [← mul_assoc, hxb, mul_assoc, ← (K.action.commute_euler a).eq, ← ha, coeffForm_mul_X_pow,
      ← mul_smul_comm, map_mul toLaurent, toLaurent_X_pow, ← mul_assoc, hT, one_mul]
  · refine DFunLike.ext _ _ fun x => (LaurentPolynomial.isUnit_T N).mul_left_cancel ?_
    refine (v.apply_mul_pow x N).symm.trans (((hasClass_iff_forall_mul_euler hM hp hK).1 hv
      (x * parameterClass M ^ N) (fixedPullback i K.smul_apply x * (K.obstructionAction.euler * a))
        ?_).trans ?_)
    · rw [map_mul, map_pow, parameterClass_eq, fixedPullback_borelParameter, ha, mul_assoc,
        (K.obstructionAction.commute_euler (a * _)).eq]
      simp only [mul_assoc]
    · change _ = _ * L x
      rw [hL, mul_left_comm, ← mul_assoc (LaurentPolynomial.T _), hT, one_mul]

end ObstructionChart

end GromovWitten
