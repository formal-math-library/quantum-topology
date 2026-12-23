/-
The class of the normal cone of a chart of an obstruction theory.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.FundamentalClass
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.NormalCone
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Scaled

/-!
# The class of the normal cone

A chart of an obstruction theory describes objects as the zeros of a section `s` of a bundle `O` of
obstructions over the space of deformations.  The normal cone `C` of the zeros lies in `O`.  Its
cycle `[C]` is the limit of the graphs of the multiples `c • s` for `c → ∞`.  It is a class of the
equivariant homology of `C`, and its image under the Thom isomorphism of `O` is the virtual class.

## Main definitions

* `GromovWitten.ObstructionChart.cone`: the normal cone.
* `GromovWitten.ObstructionChart.IsConeCycle`: a class is the cycle `[C]`.
* `GromovWitten.ObstructionChart.HasConeClass`: a class of the objects is the image of `[C]`.

## Main results

* `GromovWitten.ObstructionChart.exists_isConeCycle`: the cycle `[C]` exists.
* `GromovWitten.ObstructionChart.IsConeCycle.apply_eq`: its image does not depend on a choice.
* `GromovWitten.ObstructionChart.hasConeClass_iff_hasClass`: the image is the localised top Chern
  class of the section.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli Polynomial
  Bornology
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

open EquivariantHomology

/-- A map that raises the action to a power multiplies the parameter. -/
theorem pullback_powerQuotientMap_parameterClass {P P' : Type} [TopologicalSpace P]
    [TopologicalSpace P'] [MulAction (Unit → ℂˣ) P] [MulAction (Unit → ℂˣ) P'] (k : ℕ)
    (g : C(P, P')) (hg : ∀ (t : Unit → ℂˣ) x, g (t • x) = t ^ k • g x) :
    ComplexCohomology.pullback (powerQuotientMap k g hg) (parameterClass P') =
      (k : ℂ) • parameterClass P := by
  have hν : ∀ (t : ℂˣ) v, seqPow k (t • v) = t ^ (k : ℤ) • seqPow k v :=
    fun t v => Subtype.ext ((smul_pow (t : ℂ) v.1 k).trans (by
      rw [zpow_natCast]
      rfl))
  let r (P : Type) [TopologicalSpace P] [MulAction (Unit → ℂˣ) P] :
      C(HomotopyQuotient Unit P, HomotopyQuotient Unit (Still Unit)) :=
    homotopyQuotientMap id (.const P ()) fun _ _ => rfl
  have hr (P : Type) [TopologicalSpace P] [MulAction (Unit → ℂˣ) P] :
      ComplexCohomology.pullback (r P) (parameter Unit) = parameterClass P :=
    (congrArg _ (parameterClass_eq (Still Unit)).symm).trans
      (pullback_parameterClass (M' := Still Unit) (.const P ()) fun _ _ => rfl)
  rw [← hr P', ← hr P, pullback_pullback, ← map_smul]
  refine Eq.trans ?_ (congrArg (ComplexCohomology.pullback (r P)) (pullback_powerMap_parameter
    (g := .id Unit) (map_seqLineMap hν)))
  rw [pullback_pullback]
  exact congrArg (fun f => ComplexCohomology.pullback f (parameter Unit))
    (homotopyQuotient_ext fun _ => rfl)

/-- Cocycles that differ by a relative coboundary have the same class. -/
private theorem of_mk_eq_of_sub_mem {X : Type} [TopologicalSpace X] {S : Set X} {n : ℕ}
    {φ ψ : singularCocyclesB ℂ X ℂ n} (h : φ.1 - ψ.1 ∈ relativeCoboundaries ℂ X ℂ S n) :
    ComplexCohomology.of n (Submodule.Quotient.mk φ) =
      ComplexCohomology.of n (Submodule.Quotient.mk ψ) := by
  refine congrArg _ (singularCohomologyB.mk_eq_mk_iff.2 ?_)
  have h1 := Orbibundle.singularCochainMap_mem_singularCoboundaries (.id X) h
  rwa [singularCochainMap_id] at h1

/-- The product of a class of the space and a relative class depends only on the classes. -/
private theorem cup_sub_cup_mem_relativeCoboundaries {X : Type} [TopologicalSpace X] {T : Set X}
    {p q N : ℕ} {φ φ' : singularCochain X ℂ p} {ψ ψ' : singularCochain X ℂ q}
    (h : φ - φ' ∈ relativeCoboundaries ℂ X ℂ ∅ p) (h' : ψ - ψ' ∈ relativeCoboundaries ℂ X ℂ T q)
    (hφ : φ ∈ singularCocyclesB ℂ X ℂ p) (hψ : ψ' ∈ relativeCocycles ℂ X ℂ T q) (hN : p + q = N) :
    cochainCupAux (LinearMap.mul ℂ ℂ) p q N φ ψ - cochainCupAux (LinearMap.mul ℂ ℂ) p q N φ' ψ' ∈
      relativeCoboundaries ℂ X ℂ T N := by
  have h1 := Submodule.add_mem _ (cup_mem_relativeCoboundaries hφ h' hN)
    (mem_relativeCoboundaries_of_triad (cup_mem_triadCoboundaries_left h hψ hN))
  rwa [map_sub, map_sub, LinearMap.sub_apply, sub_add_sub_cancel] at h1

/-- The coefficients of a Laurent polynomial after a change of the parameter. -/
private theorem coeff_toLaurent_comp (p : ℂ[X]) (m : ℂ) (n : ℤ) :
    (toLaurent (p.comp (C m * X))).coeff n = m ^ n * (toLaurent p).coeff n := by
  by_cases h : n ∈ range ((↑) : ℕ → ℤ)
  · obtain ⟨k, rfl⟩ := h
    have h1 (p : ℂ[X]) : (toLaurent p).coeff (k : ℤ) = p.coeff k :=
      Finsupp.mapDomain_apply Nat.cast_injective _ k
    rw [h1, h1, comp_C_mul_X_coeff, zpow_natCast, mul_comm]
  · have h1 (p : ℂ[X]) : (toLaurent p).coeff n = 0 := Finsupp.mapDomain_of_notMem_range _ _ h
    rw [h1, h1, mul_zero]

namespace ObstructionChart

variable {M B : Type} [TopologicalSpace M] [MulAction (Unit → ℂˣ) M] [TopologicalSpace B] {D : ℕ}
  {aut : M → ℕ} {chart : B → OrbifoldChart D B} {i : C(B, M)} (K : ObstructionChart aut chart i)

/-- The **normal cone** `C` of the zeros of the section, with the action of the multiplicative
group. -/
def cone : SubMulAction (Unit → ℂˣ) (K.action.Space × K.obstructionAction.Space) where
  carrier := K.normalCone
  smul_mem' t _ h := K.act_mem_normalCone h (t ())

/-- The deformations of the vectors of the cone, on the homotopy quotients. -/
def coneFst : C(HomotopyQuotient Unit K.cone, HomotopyQuotient Unit K.action.Space) :=
  homotopyQuotientMap id (ContinuousMap.fst.comp (subInclusion K.cone)) fun _ _ => rfl

/-- The vectors of the cone as obstructions, on the homotopy quotients. -/
def coneSnd : C(HomotopyQuotient Unit K.cone, HomotopyQuotient Unit K.obstructionAction.Space) :=
  homotopyQuotientMap id (ContinuousMap.snd.comp (subInclusion K.cone)) fun _ _ => rfl

/-- The graph of the multiple `c • s` of the section `s`. -/
def graph (c : ℂ) : C(K.action.Space, K.action.Space × K.obstructionAction.Space) :=
  ⟨fun x => (x, K.obstructions.unweighted.scale c (K.toFun x)), continuous_id.prodMk
    (K.obstructions.unweighted.continuous_scale.comp (.prodMk continuous_const
      K.toFun.continuous))⟩

theorem graph_smul (c : ℂ) (t : Unit → ℂˣ) (x : K.action.Space) :
    K.graph c (t • x) = t • K.graph c x :=
  Prod.ext rfl ((congrArg _ (K.toFun_act (t ()) x)).trans
    (K.obstructionAction.act_unweighted_scale (t ()) c _).symm)

variable [CompactSpace B] [T2Space B] [Nonempty B] {weight : B → ℕ}

/-- The class `γ` of the equivariant homology of the normal cone `C` **is the cycle** `[C]`: the
limit of the graphs of the multiples `c • s` of the section for `c → ∞`.  When `c` is large, its
image is the push-forward of the fundamental class of the deformations by the graph. -/
def IsConeCycle (hB : IsOrbifoldAtlas weight chart) (γ : EquivariantHomology K.cone) : Prop :=
  ∃ ν, K.action.IsFundamentalClass hB ν ∧ ∀ᶠ c in cobounded ℂ,
    map (subInclusion K.cone) (subInclusion_smul K.cone) γ = map (K.graph c) (K.graph_smul c) ν

/-- The class of the cocycle `w` of the deformations **extends** that of the cocycle `x` of the
objects.  The support of `x` is closed and lies in the part of `M` that the chart describes: `x`
vanishes on an open set `U` which covers the rest.  The classes agree on the zeros of the section,
where the support of `w` consists of the points over the support of `x`. -/
structure Extends {k : ℕ} (x : singularCocyclesB ℂ (HomotopyQuotient Unit M) ℂ k)
    (w : singularCocyclesB ℂ (HomotopyQuotient Unit K.action.Space) ℂ k)
    (U : Set (HomotopyQuotient Unit M)) (S : Set (HomotopyQuotient Unit K.action.Space)) :
    Prop where
  isOpen_left : IsOpen U
  union_range : U ∪ range K.borelToSpace = univ
  mem_left : x.1 ∈ relativeCochains ℂ _ ℂ U k
  isOpen_right : IsOpen S
  compl_union : (S ∪ K.nonzeros)ᶜ = K.borelInclusion '' (K.borelToSpace ⁻¹' U)ᶜ
  mem_right : w.1 ∈ relativeCochains ℂ _ ℂ S k
  sub_mem : singularCochainMap ℂ ℂ k K.borelInclusion w.1 -
    singularCochainMap ℂ ℂ k K.borelToSpace x.1 ∈
      relativeCoboundaries ℂ _ ℂ (K.borelToSpace ⁻¹' U) k

/-- The class `v` of the equivariant homology of `M` **is the image of the cycle `[C]` of the normal
cone under the Thom isomorphism** of the bundle of obstructions, on the open part of `M` that the
chart describes: its value at `x` is the value of the cycle at the product of `x` with the Thom
class, divided by the number of sheets.  The coefficients take part in the power with which the
scalars act on the objects. -/
def HasConeClass (hB : IsOrbifoldAtlas weight chart) (v : EquivariantHomology M) : Prop :=
  ∃ γ, K.IsConeCycle hB γ ∧ ∀ {k : ℕ} {x w U S}, K.Extends (k := k) x w U S → ∀ n : ℤ,
    (K.power : ℂ) ^ n * (v (ComplexCohomology.of k (Submodule.Quotient.mk x))).coeff n =
      (K.degree : ℂ)⁻¹ * (γ (ComplexCohomology.pullback K.coneFst (ComplexCohomology.of k
        (Submodule.Quotient.mk w)) * ComplexCohomology.pullback K.coneSnd
          K.obstructionAction.thomClass)).coeff n

variable {K} {hB : IsOrbifoldAtlas weight chart}

/-- The cycle of the normal cone exists. -/
theorem exists_isConeCycle (hB : IsOrbifoldAtlas weight chart) : ∃ γ, K.IsConeCycle hB γ := by
  obtain ⟨β, hβ⟩ := Orbibundle.LinearAction.exists_isFundamentalClass_mapZero K.eq_zero_of_act hB
  let z : C(Still B, K.cone) := ⟨fun b => ⟨(K.deformations.zero b, K.obstructions.zero b),
    K.toFun_zero b ▸ Orbibundle.mk_apply_mem_normalCone ⟨b, (K.toFun_zero b).symm⟩⟩,
      (K.deformations.zero.continuous.prodMk K.obstructions.zero.continuous).subtype_mk _⟩
  have hz (t : Unit → ℂˣ) (b : Still B) : z (t • b) = t • z b := Subtype.ext (Prod.ext
    (K.action.act_zero (t ()) b).symm (K.obstructionAction.act_zero (t ()) b).symm)
  refine ⟨map z hz β, _, hβ, .of_forall fun c => DFunLike.ext _ _ fun x => congrArg β ?_⟩
  have h : (homotopyQuotientMap id (subInclusion K.cone) (subInclusion_smul K.cone)).comp
      (homotopyQuotientMap id z hz) =
        (homotopyQuotientMap id (K.graph c) (K.graph_smul c)).comp K.action.borelZero :=
    homotopyQuotient_ext fun p => congrArg (fun y => toHomotopyQuotient (ι := Unit)
      (P := K.action.Space × K.obstructionAction.Space) ((K.deformations.zero p.1, y), p.2))
        ((K.obstructions.unweighted.scale_zero c p.1).symm.trans
          (congrArg _ (K.toFun_zero p.1).symm))
  exact (pullback_pullback ..).trans
    ((congrArg (fun f => ComplexCohomology.pullback f x) h).trans (pullback_pullback ..).symm)

/-- **The value of the cycle at a product with the Thom class** is that of the deformations at the
product with the localised Euler class of the section. -/
theorem IsConeCycle.exists_apply_eq {γ : EquivariantHomology K.cone} (h : K.IsConeCycle hB γ) :
    ∃ ν, K.action.IsFundamentalClass hB ν ∧
      ∀ x, γ (ComplexCohomology.pullback K.coneFst x * ComplexCohomology.pullback K.coneSnd
        K.obstructionAction.thomClass) =
          ν (x * ComplexCohomology.pullback K.borelMap K.obstructionAction.thomClass) := by
  obtain ⟨ν, hν, h⟩ := h
  obtain ⟨c, hc⟩ := h.exists
  refine ⟨ν, hν, fun x => ?_⟩
  let p₁ : C(HomotopyQuotient Unit (K.action.Space × K.obstructionAction.Space), _) :=
    homotopyQuotientMap (P' := K.action.Space) id .fst fun _ _ => rfl
  let p₂ : C(HomotopyQuotient Unit (K.action.Space × K.obstructionAction.Space), _) :=
    homotopyQuotientMap (P' := K.obstructionAction.Space) id .snd fun _ _ => rfl
  let j := homotopyQuotientMap id (subInclusion K.cone) (subInclusion_smul K.cone)
  let g := homotopyQuotientMap id (K.graph c) (K.graph_smul c)
  have h1 : γ (ComplexCohomology.pullback j (ComplexCohomology.pullback p₁ x *
      ComplexCohomology.pullback p₂ K.obstructionAction.thomClass)) =
        ν (ComplexCohomology.pullback g (ComplexCohomology.pullback p₁ x *
          ComplexCohomology.pullback p₂ K.obstructionAction.thomClass)) := DFunLike.congr_fun hc _
  rw [map_mul (ComplexCohomology.pullback j), map_mul (ComplexCohomology.pullback g),
    pullback_pullback, pullback_pullback, pullback_pullback, pullback_pullback,
    show p₁.comp j = K.coneFst from homotopyQuotient_ext fun _ => rfl,
    show p₂.comp j = K.coneSnd from homotopyQuotient_ext fun _ => rfl,
    show p₁.comp g = .id _ from homotopyQuotient_ext fun _ => rfl,
    show p₂.comp g = (K.obstructionAction.borelScale c).comp K.borelMap from
      homotopyQuotient_ext fun _ => rfl] at h1
  refine h1.trans (congrArg ν (congrArg₂ (· * ·) (DFunLike.congr_fun
    (singularCohomologyRingMap_id ..) x) ((pullback_pullback ..).symm.trans (congrArg _ ?_))))
  refine Function.LeftInverse.injective K.obstructionAction.pullback_borelProj_pullback_borelZero
    ((pullback_pullback ..).trans (congrArg (fun f => ComplexCohomology.pullback f
      K.obstructionAction.thomClass) (homotopyQuotient_ext fun p => ?_)))
  exact congrArg (fun y => toHomotopyQuotient (ι := Unit) (P := K.obstructionAction.Space) (y, p.2))
    (K.obstructions.unweighted.scale_zero c p.1)

omit [T2Space B] in
/-- The product of a class of the deformations with the localised Euler class of the section. -/
theorem mul_pullback_thomClass {S T : Set (HomotopyQuotient Unit K.action.Space)} {k n : ℕ}
    {w : singularCocyclesB ℂ (HomotopyQuotient Unit K.action.Space) ℂ k}
    {χ : singularCocyclesB ℂ (HomotopyQuotient Unit K.action.Space) ℂ n}
    (hn : k + 2 * K.obstructionRank = n) (h : IsCup S T w.1 (singularCochainMap ℂ ℂ
      (2 * K.obstructionRank) K.borelMap K.obstructionAction.thomCochain) χ.1) :
    ComplexCohomology.of k (Submodule.Quotient.mk w) *
        ComplexCohomology.pullback K.borelMap K.obstructionAction.thomClass =
      ComplexCohomology.of n (Submodule.Quotient.mk χ) := by
  obtain ⟨u, hu, h'⟩ := exists_of_mul_of_mk hn w (singularCocycleMap ℂ ℂ (2 * K.obstructionRank)
    K.borelMap ⟨_, K.obstructionAction.thomCochain_mem.2⟩)
  have h1 : χ.1 - u.1 ∈ triadCoboundaries ℂ _ ℂ S T n := hu ▸ h
  refine (congrArg (_ * ·) ((pullback_of ..).trans (congrArg _ ?_))).trans
    (h'.trans (of_mk_eq_of_sub_mem (mem_relativeCoboundaries_of_triad h1)).symm)
  exact singularCohomologyB.map_mk ..

/-- **The image of the cycle** under the Thom isomorphism does not depend on the choice of the
cycle. -/
theorem IsConeCycle.apply_eq {γ γ' : EquivariantHomology K.cone} (h : K.IsConeCycle hB γ)
    (h' : K.IsConeCycle hB γ') (x : ComplexCohomology (HomotopyQuotient Unit K.action.Space)) :
    γ (ComplexCohomology.pullback K.coneFst x * ComplexCohomology.pullback K.coneSnd
      K.obstructionAction.thomClass) = γ' (ComplexCohomology.pullback K.coneFst x *
        ComplexCohomology.pullback K.coneSnd K.obstructionAction.thomClass) := by
  obtain ⟨ν, hν, h⟩ := h.exists_apply_eq
  obtain ⟨ν', hν', h'⟩ := h'.exists_apply_eq
  rw [h, h', hν.eq K.eq_zero_of_act hν']

variable {v : EquivariantHomology M}

/-- The image of the cycle of the normal cone is the class of the chart. -/
theorem HasConeClass.hasClass (h : K.HasConeClass hB v) : K.HasClass hB v.1 := by
  obtain ⟨γ, hγ, h⟩ := h
  obtain ⟨ν, hν, hγν⟩ := hγ.exists_apply_eq
  intro k l x w b U S hkl hU hUK hx hS hSK hw hwx hb
  have hm : (K.power : ℂ) ≠ 0 := Nat.cast_ne_zero.2 K.power_pos.ne'
  let P := coeffForm hB.integral (toPolynomial B (ComplexCohomology.of l (Submodule.Quotient.mk b)))
  obtain ⟨χ, hχ, h1⟩ := K.action.exists_thomClass_mul_eq hkl.symm b
  rw [← hχ] at hb
  have h2 (n : ℤ) := h (w := ⟨w, hw.2⟩) ⟨hU, hUK, hx, hS, hSK, hw.1, hwx⟩ n
  simp only [hγν, mul_pullback_thomClass (w := ⟨w, hw.2⟩) rfl hb, ← h1, hν.apply] at h2
  refine ⟨(K.degree : ℂ)⁻¹ • P.comp (C (K.power : ℂ)⁻¹ * X), LaurentPolynomial.ext fun n => ?_, ?_⟩
  · rw [smul_eq_C_mul, toLaurent_C_mul_eq, ← LaurentPolynomial.smul_eq_C_mul]
    refine mul_left_cancel₀ (zpow_ne_zero n hm) ((h2 n).trans ?_)
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_toLaurent_comp, smul_eq_mul,
      mul_left_comm, ← mul_assoc (_ ^ n), ← mul_zpow, mul_inv_cancel₀ hm, one_zpow, one_mul]
  · rw [smul_comp, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hm,
      C_1, one_mul, comp_X]

/-- A power of the parameter has its support at the zero vectors.  It comes from the objects. -/
theorem exists_parameter_cocycles : ∃ (N : ℕ)
    (κ : singularCocyclesB ℂ (HomotopyQuotient Unit K.action.Space) ℂ (2 * N))
    (q : singularCocyclesB ℂ (HomotopyQuotient Unit M) ℂ (2 * N)), K.rank ≤ N ∧
      κ.1 ∈ relativeCochains ℂ _ ℂ (range K.action.borelZero)ᶜ (2 * N) ∧
      parameterClass K.action.Space ^ N =
        ComplexCohomology.of (2 * N) (Submodule.Quotient.mk κ) ∧
      (K.power : ℂ) ^ N • ComplexCohomology.of (2 * N) (Submodule.Quotient.mk q) =
        parameterClass M ^ N ∧
      singularCochainMap ℂ ℂ (2 * N) K.borelInclusion κ.1 -
        singularCochainMap ℂ ℂ (2 * N) K.borelToSpace q.1 ∈
          relativeCoboundaries ℂ _ ℂ ∅ (2 * N) := by
  have hm : (K.power : ℂ) ≠ 0 := Nat.cast_ne_zero.2 K.power_pos.ne'
  obtain ⟨N, κ, hN, hκ, hκN⟩ :=
    Orbibundle.LinearAction.exists_parameterClass_pow_eq K.eq_zero_of_act
  obtain ⟨q, hq⟩ : ∃ q : singularCocyclesB ℂ (HomotopyQuotient Unit M) ℂ (2 * N),
      (K.power : ℂ) ^ N • ComplexCohomology.of (2 * N) (Submodule.Quotient.mk q) =
        parameterClass M ^ N := by
    have h1 : IsPureDegree 2 (parameterClass M) := IsPureDegree.pullback _ ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : IsPureDegree (2 * N) (parameterClass M ^ N) := mul_comm N 2 ▸ h1.pow N
    obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ (((K.power : ℂ) ^ N)⁻¹ • a)
    refine ⟨q, (congrArg _ ((congrArg _ hq).trans (map_smul _ _ a))).trans ?_⟩
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero N hm), one_smul, ha]
  refine ⟨N, κ, q, hN, hκ, hκN, hq, ?_⟩
  have h1 := congrArg (ComplexCohomology.pullback K.borelToSpace) hq
  rw [map_smul, map_pow, borelToSpace, pullback_powerQuotientMap_parameterClass,
    _root_.smul_pow] at h1
  have h2 := congrArg (ComplexCohomology.pullback K.borelInclusion) hκN
  rw [map_pow, borelInclusion, pullback_parameterClass] at h2
  have h3 := h2.symm.trans (smul_right_injective _ (pow_ne_zero N hm) h1).symm
  exact OpenCochains.mem_singularCoboundariesB_iff.1 (singularCohomologyB.mk_eq_mk_iff.1
    (DirectSum.of_injective (2 * N) ((pullback_of K.borelInclusion _ _).symm.trans
      (h3.trans (pullback_of K.borelToSpace _ _)))))

/-- The values of `v` after multiplication with a power of the parameter. -/
theorem HasClass.exists_parameter_pow [T2Space M] [ContinuousConstSMul (Unit → ℂˣ) M]
    (h : K.HasClass hB v.1) {k : ℕ} {x : singularCocyclesB ℂ (HomotopyQuotient Unit M) ℂ k}
    {w : singularCocyclesB ℂ (HomotopyQuotient Unit K.action.Space) ℂ k}
    {U : Set (HomotopyQuotient Unit M)} {S : Set (HomotopyQuotient Unit K.action.Space)}
    (hE : K.Extends x w U S) :
    ∃ (N : ℕ) (p : ℂ[X]) (y : ComplexCohomology (HomotopyQuotient Unit (Still B))),
      LaurentPolynomial.T N * v (ComplexCohomology.of k (Submodule.Quotient.mk x)) =
        (K.power : ℂ) ^ N • toLaurent p ∧
      parameterClass K.action.Space ^ N * (ComplexCohomology.of k (Submodule.Quotient.mk w) *
        ComplexCohomology.pullback K.borelMap K.obstructionAction.thomClass) =
          K.action.thomClass * ComplexCohomology.pullback K.action.borelProj y ∧
      p.comp (C (K.power : ℂ) * X) =
        (K.degree : ℂ)⁻¹ • coeffForm hB.integral (toPolynomial B y) := by
  obtain ⟨N, κ, q, hN, hκ, hκN, hq, hqκ⟩ := exists_parameter_cocycles (K := K)
  obtain ⟨x', hx', hqx⟩ := exists_of_mul_of_mk rfl q x
  obtain ⟨w', hw', hκw⟩ := exists_of_mul_of_mk rfl κ w
  -- the fixed points are added to the support
  let U' : Set (HomotopyQuotient Unit M) := toHomotopyQuotient '' {p | p.1 ∉ range i}
  let S' := (range K.action.borelZero)ᶜ
  have hU' : IsOpen U' := (isOpenQuotientMap_toOrbitSpace _).isOpenMap _
    ((isCompact_range i.continuous).isClosed.isOpen_compl.preimage continuous_fst)
  have hKU' : K.borelToSpace ⁻¹' U' = K.borelInclusion ⁻¹' S' := K.preimage_borelToSpace
  have hKS' : K.nonzeros ⊆ S' := by
    rintro _ hz ⟨b, rfl⟩
    exact hz ⟨b, (DFunLike.congr_fun K.borelMap_comp_borelZero b).symm⟩
  have hz : S'ᶜ ⊆ range K.borelInclusion := by
    rw [compl_compl, ← K.borelInclusion_comp_borelZero]
    exact fun _ ⟨b, hb⟩ => ⟨K.borelZero b, hb⟩
  have hSU : (S ∩ S' ∪ K.nonzeros)ᶜ = K.borelInclusion '' (K.borelToSpace ⁻¹' (U ∩ U'))ᶜ := by
    rw [inter_union_distrib_right, union_eq_left.2 hKS', compl_inter, hE.compl_union,
      preimage_inter, compl_inter, image_union, hKU', ← preimage_compl (f := K.borelInclusion),
      image_preimage_eq_of_subset hz]
  -- the class of the base
  have hK : IsOpen K.nonzeros :=
    K.obstructionAction.isOpen_compl_borelZero.preimage (map_continuous _)
  have hs := map_mem_relativeCocycles (mapsTo_preimage K.borelMap _)
    K.obstructionAction.thomCochain_mem
  obtain ⟨ρ, hρ, hρ'⟩ := exists_isCup hE.isOpen_right hK rfl ⟨hE.mem_right, w.2⟩ hs rfl
  have hd : 2 * N + (k + 2 * K.obstructionRank) = 2 * N + k + 2 * K.obstructionRank := by omega
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' (show 2 * K.rank ≤ 2 * N + k + 2 * K.obstructionRank by
    omega)
  obtain ⟨χ, hχ, hκρ⟩ := exists_of_mul_of_mk hd κ ⟨ρ, hρ.2⟩
  obtain ⟨b, hb⟩ := K.action.exists_cup hl.symm (χ := χ.1)
    ⟨hχ ▸ mem_relativeCochains_iff_isVanishingOn.2
      ((mem_relativeCochains_iff_isVanishingOn.1 hκ).cochainCupAux_left _ _ _ _), χ.2⟩
  have hcup : IsCup (S ∩ S') K.nonzeros w'.1 (singularCochainMap ℂ ℂ (2 * K.obstructionRank)
      K.borelMap K.obstructionAction.thomCochain) (cochainCupAux (LinearMap.mul ℂ ℂ) l (2 * K.rank)
        (2 * N + k + 2 * K.obstructionRank) (singularCochainMap ℂ ℂ l K.action.borelProj b.1)
          K.action.thomCochain) := by
    have h1 := cup_mem_triadCoboundaries κ.2 hρ' hd
    rw [map_sub, ← cochainCupAux_mul_assoc rfl rfl hd, ← hχ, ← hw'] at h1
    have h2 := IsCup.map (φ := w'.1) h1 (.id _) (S' := S ∩ S') (T' := K.nonzeros) inter_subset_left
      (mapsTo_id _)
    rw [singularCochainMap_id] at h2
    exact IsCup.congr_right h2 hb inter_subset_right hKS'
  have hagree : singularCochainMap ℂ ℂ (2 * N + k) K.borelInclusion w'.1 -
      singularCochainMap ℂ ℂ (2 * N + k) K.borelToSpace x'.1 ∈
        relativeCoboundaries ℂ _ ℂ (K.borelToSpace ⁻¹' (U ∩ U')) (2 * N + k) := by
    have h1 := OpenCochains.singularCochainMap_mem_relativeCoboundaries (f := .id _)
      (S := K.borelToSpace ⁻¹' (U ∩ U')) (fun z hz => hz.1)
      (cup_sub_cup_mem_relativeCoboundaries hqκ hE.sub_mem
        (singularCocycleMap ℂ ℂ (2 * N) K.borelInclusion κ).2 (map_mem_relativeCocycles
          (mapsTo_preimage K.borelToSpace U) ⟨hE.mem_left, x.2⟩) rfl)
    rwa [singularCochainMap_id, LinearMap.id_apply, ← singularCochainMap_cochainCupAux,
      ← singularCochainMap_cochainCupAux, ← hw', ← hx'] at h1
  have hxU : x'.1 ∈ relativeCochains ℂ _ ℂ (U ∩ U') (2 * N + k) := hx' ▸
    relativeCochains_le_of_subset inter_subset_left _
      (cup_mem_relativeCocycles q.2 ⟨hE.mem_left, x.2⟩ rfl).1
  have hwS : w'.1 ∈ relativeCocycles ℂ _ ℂ (S ∩ S') (2 * N + k) := ⟨hw' ▸
    relativeCochains_le_of_subset inter_subset_left _
      (cup_mem_relativeCocycles κ.2 ⟨hE.mem_right, w.2⟩ rfl).1, w'.2⟩
  obtain ⟨p, hp, hp'⟩ := h x' w'.1 b (U ∩ U') (S ∩ S') hl (hE.isOpen_left.inter hU')
    (by rw [inter_union_distrib_right, hE.union_range, K.union_range_borelToSpace, univ_inter])
    hxU (hE.isOpen_right.inter K.action.isOpen_compl_borelZero) hSU hwS hagree hcup
  obtain ⟨χ₀, hχ₀, h2⟩ := K.action.exists_thomClass_mul_eq hl.symm b
  refine ⟨N, p, _, ?_, ?_, hp'⟩
  · rw [← apply_pow_mul, ← hq, smul_mul_assoc, hqx, ← hp]
    exact map_smul v.1 _ _
  · rw [hκN, h2, mul_pullback_thomClass (χ := ⟨ρ, hρ.2⟩) rfl hρ', hκρ]
    exact of_mk_eq_of_sub_mem (hχ₀ ▸ hb)

/-- The class of the chart is the image of the cycle of the normal cone. -/
theorem HasClass.hasConeClass [T2Space M] [ContinuousConstSMul (Unit → ℂˣ) M]
    (h : K.HasClass hB v.1) : K.HasConeClass hB v := by
  obtain ⟨γ, hγ⟩ := exists_isConeCycle (K := K) hB
  obtain ⟨ν, hν, hγν⟩ := hγ.exists_apply_eq
  refine ⟨γ, hγ, fun {k x w U S} hE n => ?_⟩
  have hm : (K.power : ℂ) ≠ 0 := Nat.cast_ne_zero.2 K.power_pos.ne'
  obtain ⟨N, p, y, hv, hy, hp⟩ := h.exists_parameter_pow hE
  have hT (f : ℂ[T;T⁻¹]) : (LaurentPolynomial.T N * f).coeff (N + n) = f.coeff n :=
    (AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff n fun _ _ => add_right_inj _).trans (one_mul _)
  have h1 := congrArg (fun f => (toLaurent f).coeff (N + n)) hp
  simp only [coeff_toLaurent_comp, smul_eq_C_mul, toLaurent_C_mul_eq,
    ← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul, ← hν.apply, ← hy, apply_pow_mul, hT] at h1
  rw [hγν, ← hT (v _), hv, ← h1, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    zpow_add₀ hm, zpow_natCast]
  ring

/-- **The image of the cycle of the normal cone is the localised top Chern class** of the section:
the class of the chart. -/
theorem hasConeClass_iff_hasClass [T2Space M] [ContinuousConstSMul (Unit → ℂˣ) M] :
    K.HasConeClass hB v ↔ K.HasClass hB v.1 :=
  ⟨HasConeClass.hasClass, HasClass.hasConeClass⟩

end ObstructionChart

end GromovWitten
