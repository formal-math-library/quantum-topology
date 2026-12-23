/-
Algebras with reduced fibres of the moment map to first order.
-/
import Canon.Lemmas.CharacterVariety.CoordinateRings
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Pairs
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.TangentVector
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The zero loci of pairs are coisotropic

A Hamiltonian algebra is tame when, at every point, a tangent vector killing all comoments kills
every function vanishing on the fibre of the moment map through the point.  For a tame algebra
of finite type and any pairing of factors the radical of the moment ideal of the pairs is closed
under the bracket: at a point of the zero locus the differential of a function vanishing there
is a combination of those of the comoments, so its Hamiltonian vector is tangent to the orbit of
the pairs up to a vector killing all comoments.

## Main results

* `GarsideBaxter.MooreTachikawa.IsTame`: tameness.
* `GarsideBaxter.MooreTachikawa.IsTame.bracket_mem_radical`: the zero loci are coisotropic.
-/

noncomputable section

open RightComodule

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup} {α κ : Type}

/-- A tangent vector at any point that kills all comoments kills every function that vanishes on
the fibre of the moment map through the point. -/
def IsTame (X : HamiltonianAlgebra fun _ : α ↦ G) : Prop :=
  ∀ (χ : X.carrier →ₐ[ℂ] ℂ) (v : X.carrier →ₗ[ℂ] ℂ), IsTangentAt χ v →
    (∀ a ξ, v ((X.action a).comoment ξ) = 0) →
    ∀ f, (∀ χ' : X.carrier →ₐ[ℂ] ℂ,
      (∀ a ξ, χ' ((X.action a).comoment ξ) = χ ((X.action a).comoment ξ)) → χ' f = 0) → v f = 0

variable {X : HamiltonianAlgebra fun _ : α ↦ G}

/-- Comoments of different factors commute. -/
theorem bracket_comoment_of_ne [Algebra.Smooth ℂ G.functions] {a b : α} (hab : a ≠ b)
    (ξ η : G.LieAlg) :
    X.poisson.bracket ((X.action a).comoment ξ) ((X.action b).comoment η) = 0 := by
  rw [(X.action a).bracket_comoment_eq_infinitesimal]
  exact infinitesimal_of_mem_invariants _ (HamiltonianAction.isPointDerivation_toForm ξ)
    ((X.action a).mem_invariants fun g ↦ X.act_comoment a b hab g η)

/-- A tame algebra has, at a point whose fibre lies in the zero set of `f`, the differential of
`f` in the span of those of the comoments. -/
theorem IsTame.exists_differential [Fintype α] (hX : IsTame X) (χ : X.carrier →ₐ[ℂ] ℂ)
    (f : X.carrier) (hf : ∀ χ' : X.carrier →ₐ[ℂ] ℂ,
      (∀ a ξ, χ' ((X.action a).comoment ξ) = χ ((X.action a).comoment ξ)) → χ' f = 0) :
    ∃ c : α → G.LieAlg, ∀ v, IsTangentAt χ v → v f = ∑ a, v ((X.action a).comoment (c a)) := by
  classical
  let V : Submodule ℂ (X.carrier →ₗ[ℂ] ℂ) := tangentSpace χ
  let Φ : V →ₗ[ℂ] α → Module.Dual ℂ G.LieAlg := LinearMap.pi fun a ↦
    LinearMap.lcomp ℂ ℂ (X.action a).comoment ∘ₗ V.subtype
  let φ : V →ₗ[ℂ] ℂ := LinearMap.applyₗ f ∘ₗ V.subtype
  have hker : LinearMap.ker Φ ≤ LinearMap.ker φ := fun v hv ↦
    hX χ v v.2 (fun a ξ ↦ LinearMap.congr_fun (congrFun (LinearMap.mem_ker.mp hv) a) ξ) f hf
  obtain ⟨c, hc⟩ := LinearMap.exists_extend
    ((LinearMap.ker Φ).liftQ φ hker ∘ₗ Φ.quotKerEquivRange.symm.toLinearMap)
  refine ⟨fun a ↦ (Module.evalEquiv ℂ G.LieAlg).symm
    (c ∘ₗ LinearMap.single ℂ (fun _ : α ↦ Module.Dual ℂ G.LieAlg) a), fun v hv ↦ ?_⟩
  have h : c (Φ ⟨v, hv⟩) = v f := by
    refine (LinearMap.congr_fun hc ⟨Φ ⟨v, hv⟩, LinearMap.mem_range_self Φ _⟩).trans ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact (congrArg _ (Φ.quotKerEquivRange_symm_apply_image ⟨v, hv⟩ _)).trans
      (Submodule.liftQ_apply _ φ ⟨v, hv⟩)
  refine h.symm.trans ?_
  conv_lhs => rw [show Φ ⟨v, hv⟩ = ∑ a, Pi.single a (Φ ⟨v, hv⟩ a) from
    (Finset.univ_sum_single _).symm]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ ↦
    (Module.apply_evalEquiv_symm_apply ℂ G.LieAlg (Φ ⟨v, hv⟩ a)
      (c ∘ₗ LinearMap.single ℂ (fun _ : α ↦ Module.Dual ℂ G.LieAlg) a)).symm

/-- For a tame algebra of finite type the radical of the moment ideal of any pairing is closed
under the bracket. -/
theorem IsTame.bracket_mem_radical [Finite α] [Algebra.Smooth ℂ G.functions]
    [Algebra.FiniteType ℂ X.carrier] (hX : IsTame X) {i j : κ → α}
    (hij : Function.Injective (Sum.elim i j)) {f f' : X.carrier}
    (hf : f ∈ (pairIdeal X i j).radical) (hf' : f' ∈ (pairIdeal X i j).radical) :
    X.poisson.bracket f f' ∈ (pairIdeal X i j).radical := by
  classical
  have := Fintype.ofFinite α
  have : Finite κ := Finite.of_injective i (hij.comp Sum.inl_injective)
  have := Fintype.ofFinite κ
  set I := pairIdeal X i j
  suffices IsNilpotent (Ideal.Quotient.mk I (X.poisson.bracket f f')) from
    let ⟨n, hn⟩ := this
    ⟨n, Ideal.Quotient.eq_zero_iff_mem.mp ((map_pow _ _ _).trans hn)⟩
  have : Algebra.FiniteType ℂ (X.carrier ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ I) Ideal.Quotient.mk_surjective
  refine Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := ℂ) fun χ₀ ↦ ?_
  let χ : X.carrier →ₐ[ℂ] ℂ := χ₀.comp (Ideal.Quotient.mkₐ ℂ I)
  show χ (X.poisson.bracket f f') = 0
  have hχI : ∀ z ∈ I, χ z = 0 := fun z hz ↦
    (congrArg χ₀ (Ideal.Quotient.eq_zero_iff_mem.mpr hz)).trans (map_zero χ₀)
  have hgen : ∀ k ξ, χ ((X.action (i k)).comoment ξ) = -χ ((X.action (j k)).comoment ξ) :=
    fun k ξ ↦ eq_neg_of_add_eq_zero_left
      ((map_add χ _ _).symm.trans (hχI _ (Ideal.subset_span ⟨(k, ξ), rfl⟩)))
  have hrad : ∀ z ∈ I.radical, ∀ χ' : X.carrier →ₐ[ℂ] ℂ,
      (∀ a ξ, χ' ((X.action a).comoment ξ) = χ ((X.action a).comoment ξ)) → χ' z = 0 := by
    intro z ⟨n, hn⟩ χ' hχ'
    have : I ≤ RingHom.ker χ' := Ideal.span_le.mpr fun _ ⟨p, hp⟩ ↦ by
      rw [SetLike.mem_coe, RingHom.mem_ker, ← hp, map_add, hχ', hχ', hgen, neg_add_cancel]
    exact eq_zero_of_pow_eq_zero ((map_pow χ' z n).symm.trans (this hn))
  have htot : ∀ h : X.carrier, (∀ p : κ × G.LieAlg, X.poisson.bracket h
      ((X.action (i p.1)).comoment p.2 + (X.action (j p.1)).comoment p.2) ∈ I) →
      ∀ z ∈ I.radical, χ (X.poisson.bracket h z) = 0 := fun h hh z hz ↦ by
    have hz' := mem_radical_of_derivation (Derivation.mk' (X.poisson.bracket h) fun a b ↦ by
      rw [X.poisson.leibniz, smul_eq_mul, smul_eq_mul]; ring)
      (fun y hy ↦ X.poisson.bracket_mem_span (fun x hx ↦ by obtain ⟨p, rfl⟩ := hx; exact hh p) hy)
      hz
    exact hrad _ hz' χ fun _ _ ↦ rfl
  have hpair : ∀ k η, ∀ z ∈ I.radical, χ (X.poisson.bracket
      ((X.action (i k)).comoment η + (X.action (j k)).comoment η) z) = 0 := fun k η ↦
    htot _ fun ⟨l, ξ⟩ ↦ by
      rcases eq_or_ne k l with rfl | hkl
      · obtain ⟨d, -, hd⟩ := exists_pairAction X hij k
        rw [← hd, ← hd, ← d.comoment_lie, hd]
        exact Ideal.subset_span ⟨(k, _), rfl⟩
      · have hii : i k ≠ i l := hij.ne fun e : Sum.inl k = Sum.inl l ↦ hkl (Sum.inl_injective e)
        have hjj : j k ≠ j l := hij.ne fun e : Sum.inr k = Sum.inr l ↦ hkl (Sum.inr_injective e)
        have hij' : i k ≠ j l := hij.ne (Sum.inl_ne_inr (a := k) (b := l))
        have hji' : j k ≠ i l := hij.ne (Sum.inr_ne_inl (a := l) (b := k))
        simp only [map_add, LinearMap.add_apply, bracket_comoment_of_ne hii,
          bracket_comoment_of_ne hjj, bracket_comoment_of_ne hij', bracket_comoment_of_ne hji',
          add_zero]
        exact zero_mem I
  obtain ⟨c, hc⟩ := hX.exists_differential χ f (hrad f hf)
  rw [X.poisson.bracket_swap, map_neg, neg_eq_zero]
  refine (hc _ (isTangentAt_bracket χ f')).trans ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [← Fintype.sum_of_injective (Sum.elim i j) hij
    (fun x ↦ χ (X.poisson.bracket f' ((X.action (Sum.elim i j x)).comoment (c (Sum.elim i j x)))))
    _ (fun a ha ↦ by
      rw [X.poisson.bracket_swap, map_neg, neg_eq_zero]
      exact htot _ (fun p ↦ by
        rw [map_add, bracket_comoment_of_ne (b := i p.1) fun e ↦ ha ⟨.inl p.1, e.symm⟩,
          bracket_comoment_of_ne (b := j p.1) fun e ↦ ha ⟨.inr p.1, e.symm⟩, add_zero]
        exact zero_mem I) f' hf') fun x ↦ rfl,
    Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  -- the difference of the two coefficients of the pair fixes the moment
  have hne : i k ≠ j k := hij.ne (Sum.inl_ne_inr (a := k) (b := k))
  have hfix : ∀ η, χ ((X.action (j k)).comoment ⁅η, c (j k) - c (i k)⁆) = 0 := fun η ↦ by
    have h := (hc _ (isTangentAt_bracket χ
      ((X.action (i k)).comoment η + (X.action (j k)).comoment η))).symm.trans (hpair k η f hf)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_add,
      LinearMap.add_apply] at h
    rw [Finset.sum_eq_add (a := i k) (b := j k) hne (fun a _ ha ↦ by
        rw [bracket_comoment_of_ne ha.1.symm, bracket_comoment_of_ne ha.2.symm, map_zero, add_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h),
      bracket_comoment_of_ne hne, bracket_comoment_of_ne hne.symm, map_zero, zero_add, add_zero,
      ← HamiltonianAction.comoment_lie, ← HamiltonianAction.comoment_lie, hgen] at h
    rw [lie_sub, map_sub, map_sub]
    linear_combination h
  have hw : χ (X.poisson.bracket ((X.action (j k)).comoment (c (j k) - c (i k))) f') = 0 :=
    hX χ _ (isTangentAt_bracket χ _) (fun b η ↦ by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      rcases eq_or_ne (j k) b with rfl | hb
      · rw [← HamiltonianAction.comoment_lie, ← lie_skew, map_neg, map_neg, hfix, neg_zero]
      · rw [bracket_comoment_of_ne hb, map_zero]) f' (hrad f' hf')
  have h0 := hpair k (c (i k)) f' hf'
  rw [X.poisson.bracket_swap f', X.poisson.bracket_swap f', map_neg, map_neg]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h0 hw
  linear_combination -h0 - hw

end GarsideBaxter.MooreTachikawa
