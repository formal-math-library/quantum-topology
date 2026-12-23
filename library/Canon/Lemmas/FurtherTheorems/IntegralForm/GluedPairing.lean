/-
The Hermitian pairing of 3-manifolds with tangles where the invariant has one value.
-/
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.FloerTheory.AbsoluteGrading.MeyerMaslov
import Canon.Lemmas.LinkPoly.BracketLoopOne
import Canon.Lemmas.FurtherTheorems.IntegralForm.Reversal
import Canon.Lemmas.WRT.AnomalyFactor
import Canon.Lemmas.WRT.EmptyExtendedValue
import Canon.Lemmas.WRT.PointStateSpace.EmptyFilling
import Canon.Lemmas.WRT.PointStateSpace.Vectors
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# The pairing of 3-manifolds where `θ_p` has one value

Let `θ_p` have at most one value on every closed 3-manifold with a framed link and let no tangle at
the banded points turn back.  Then the values on the gluings `F ∪ -G` are a Hermitian form on the
space of the surface.  At `p = 3` and `A = exp (π i / 3)` all values are `1`.  The empty 3-manifolds
of weights `n` and `m` have the value `κ ^ (n - m)`.

## Main results

* `FurtherTheorems.IntegralForm.isGluedValue_swap`: the pairing is Hermitian.
* `FurtherTheorems.IntegralForm.exists_gluedPairing`: the form on the space.
* `FurtherTheorems.IntegralForm.isGluedValue_emptyFilling`: the value of two empty 3-manifolds.
* `FurtherTheorems.IntegralForm.eq_one_of_isExtendedValue_three`,
  `FurtherTheorems.IntegralForm.hasUniqueValues_three`: the values at `p = 3`.
-/

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace

noncomputable section

namespace FurtherTheorems.IntegralForm

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}

/-- A value on the gluing of `F` and `-G` is the complex conjugate of one on that of `G` and
`-F`. -/
theorem isGluedValue_swap (hodd : Odd p) (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {F G : PointFilling P} {z : ℂ} (h : F.IsGluedValue p A G.2.1.reverse G.2.2.1 z) :
    G.IsGluedValue p A F.2.1.reverse F.2.2.1 (starRingEnd ℂ z) := by
  obtain ⟨X, LX, j₁, j₂, ⟨hg, β, hβ, hw⟩, hL, hz⟩ := h
  refine ⟨X.reverse, LX, j₂, j₁, ⟨?_, β, hβ, ?_⟩, hL.trans (Set.union_comm _ _),
    isExtendedValue_reverse hodd hp hA hz⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hg.reverse
    exact ⟨h1, h2, h3, fun w hw => ⟨(h4 w hw).1, Manifold.Orientation.neg_neg
      G.2.1.toBordismB.orientation ▸ (h4 w hw).2⟩, h5⟩
  · have : FiniteDimensional ℝ (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
      AlgebraicTopology.singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
    obtain ⟨βF, hβF, hF⟩ := F.1.1.isLagrangian
    obtain ⟨βG, hβG, hG⟩ := G.1.1.isLagrangian
    show -X.weight = G.2.1.weight + -F.2.1.weight -
      β.maslovIndexB (G.2.1.toBordismB.pushLagrangian G.1.1.lagrangian) S.lagrangian
        (F.2.1.toBordismB.pushLagrangian F.1.1.lagrangian)
    rw [FloerTheory.AbsoluteGrading.maslovIndexB_reverse hβ.isAlt
      (isLagrangianB_pushLagrangian F.2.1.toBordismB hβF hβ hF)
      (S.isLagrangian.of_isCupPairing hβ)
      (isLagrangianB_pushLagrangian G.2.1.toBordismB hβG hβ hG), hw]
    show -(F.2.1.weight + -G.2.1.weight - β.maslovIndexB
      (F.2.1.toBordismB.pushLagrangian F.1.1.lagrangian) S.lagrangian
        (G.2.1.toBordismB.pushLagrangian G.1.1.lagrangian)) = _
    ring

open Classical in
/-- Where `θ_p` has at most one value and no tangle turns back, there is a nonsingular Hermitian
form on the space of the surface with the values of the gluings `F ∪ -G`. -/
theorem exists_gluedPairing (hodd : Odd p) (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hu : HasUniqueValues p A) (hP : ∀ T : PointFilling P, ¬ T.HasTurnback) :
    ∃ B : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P →ₛₗ[starRingEnd ℂ] ℂ,
      B.flip.IsSymm ∧ B.Nondegenerate ∧ ∀ (F G : PointFilling P) (z : ℂ),
        F.IsGluedValue p A G.2.1.reverse G.2.2.1 z → B (mk p A F) (mk p A G) = z := by
  let v : PointFilling P → PointFilling P → ℂ := fun G F =>
    if h : ∃ z, F.IsGluedValue p A G.2.1.reverse G.2.2.1 z then h.choose else 0
  have hv {F G : PointFilling P} {z : ℂ} (h : F.IsGluedValue p A G.2.1.reverse G.2.2.1 z) :
      v G F = z := by
    have := G.1.2
    have h' : ∃ z, F.IsGluedValue p A G.2.1.reverse G.2.2.1 z := ⟨z, h⟩
    rw [show v G F = h'.choose from dif_pos h']
    exact hu.isGluedValue_unique F h'.choose_spec h
  have hswap (F G : PointFilling P) : v G F = starRingEnd ℂ (v F G) := by
    by_cases h : ∃ z, F.IsGluedValue p A G.2.1.reverse G.2.2.1 z
    · obtain ⟨z, hz⟩ := h
      rw [hv hz, hv (isGluedValue_swap hodd hp hA hz), Complex.conj_conj]
    · rw [show v G F = 0 from dif_neg h, show v F G = 0 from dif_neg fun ⟨z, hz⟩ =>
        h ⟨_, isGluedValue_swap hodd hp hA hz⟩, map_zero]
  have hker (G : PointFilling P) : pointKernel p A P ⊔ turnbackSpan P ≤
      LinearMap.ker (Finsupp.linearCombination ℂ (v G)) := by
    refine sup_le (fun a ha => ?_) ?_
    · simp only [pointKernel, Submodule.mem_iInf] at ha
      refine ha ⟨G.1.1, G.1.2⟩ G.2.1.reverse ⟨G.2.2.1, G.2.2.2⟩ ⟨v G, fun F => ?_⟩
      by_cases h : ∃ z, F.IsGluedValue p A G.2.1.reverse G.2.2.1 z
      · obtain ⟨z, hz⟩ := h
        exact Or.inl ((hv hz).symm ▸ hz)
      · exact Or.inr ⟨h, dif_neg h⟩
    · rw [turnbackSpan,
        Set.eq_empty_of_forall_notMem (s := {F : PointFilling P | F.HasTurnback}) hP,
        Finsupp.supported_empty]
      exact bot_le
  let φ : PointFilling P → PointStateSpace p A P →ₗ[ℂ] ℂ := fun G =>
    (pointKernel p A P ⊔ turnbackSpan P).liftQ (Finsupp.linearCombination ℂ (v G)) (hker G)
  have hφ (F G : PointFilling P) : φ G (mk p A F) = v G F :=
    (Finsupp.linearCombination_single ℂ 1 F).trans (one_smul _ _)
  let Ψ : (PointFilling P →₀ ℂ) →ₛₗ[starRingEnd ℂ] PointStateSpace p A P →ₗ[ℂ] ℂ :=
    Finsupp.lsum ℂ fun G => (LinearMap.toSpanSingleton ℂ _ (φ G)).comp
      (starLinearEquiv ℂ : ℂ ≃ₗ⋆[ℂ] ℂ).toLinearMap
  have hΨ (a : PointFilling P →₀ ℂ) (F : PointFilling P) :
      Ψ a (mk p A F) = starRingEnd ℂ (Finsupp.linearCombination ℂ (v F) a) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    show (∑ G ∈ a.support, starRingEnd ℂ (a G) • φ G) (mk p A F) = _
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [LinearMap.smul_apply, hφ, hswap, smul_eq_mul, smul_eq_mul, map_mul]
  let Φ : PointStateSpace p A P →ₛₗ[starRingEnd ℂ] PointStateSpace p A P →ₗ[ℂ] ℂ :=
    (pointKernel p A P ⊔ turnbackSpan P).liftQ Ψ fun a ha => hom_ext fun F => by
      rw [hΨ, LinearMap.mem_ker.1 (hker F ha), map_zero, LinearMap.zero_apply]
  let B := Φ.flip
  have hB (F G : PointFilling P) : B (mk p A F) (mk p A G) = v G F := by
    show Ψ (Finsupp.single G 1) (mk p A F) = _
    rw [hΨ, Finsupp.linearCombination_single, one_smul, hswap, Complex.conj_conj]
  have hl : B.SeparatingLeft := fun x hx => by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left ?_)
    simp only [pointKernel, Submodule.mem_iInf, LinearMap.mem_ker]
    intro E' N K z
    obtain ⟨M, rfl⟩ : ∃ M : ExtendedBordismB E'.1 S, M.reverse = N :=
      ⟨N.reverse, congrArg₂ ExtendedBordismB.mk N.toBordismB.reverse_reverse (neg_neg N.weight)⟩
    let G : PointFilling P := ⟨E', M, K.1, K.2⟩
    have hz : z.1 = v G := funext fun F => (z.2 F).elim (fun h => (hv (G := G) h).symm)
      fun h => h.2.trans (show v G F = 0 from dif_neg h.1).symm
    refine hz ▸ Eq.trans (LinearMap.congr_fun (f := Finsupp.linearCombination ℂ _)
      (g := (B.flip (mk p A G)).comp (Submodule.mkQ _))
      (Finsupp.lhom_ext' fun F => LinearMap.ext_ring ?_) a) (hx _)
    exact (Finsupp.linearCombination_single ℂ 1 F).trans ((one_smul _ _).trans (hB F _).symm)
  suffices hs : B.flip.IsSymm from ⟨B, hs, ⟨hl, fun y hy => hl y fun x => by
    rw [← LinearMap.flip_apply, ← hs.eq, LinearMap.flip_apply, hy, map_zero]⟩,
    fun F G z h => (hB F G).trans (hv h)⟩
  refine ⟨fun x y => ?_⟩
  show starRingEnd ℂ (B y x) = B x y
  have hspan (x : PointStateSpace p A P) : x ∈ Submodule.span ℂ (Set.range (mk p A (P := P))) :=
    span_range_mk (p := p) (A := A) (P := P) ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ => starRingEnd ℂ (B y x) = B x y) ?_ (by simp)
    (fun x x' _ _ h h' => by simp [h, h']) (fun c x _ h => by simp [h]) (hspan x)
  rintro _ ⟨F, rfl⟩
  refine Submodule.span_induction (p := fun y _ => starRingEnd ℂ (B y (mk p A F)) =
    B (mk p A F) y) ?_ (by simp) (fun x x' _ _ h h' => by simp [h, h'])
    (fun c x _ h => by simp [h]) (hspan y)
  rintro _ ⟨G, rfl⟩
  rw [hB, hB, ← hswap]

/-- The empty 3-manifold of weight `n` glued to that of weight `m` with the opposite weight has the
value `κ ^ (n - m)`. -/
theorem isGluedValue_emptyFilling (p : ℕ) (A : ℂˣ) (n m : ℤ) :
    (PointFilling.emptyFilling n).IsGluedValue p A (PointFilling.emptyFilling m).2.1.reverse
      (PointFilling.emptyFilling m).2.2.1 (kappa p A ^ (n - m)) := by
  have he (k : ℤ) : IsEmpty (PointFilling.emptyFilling k).2.1.toBordismB.carrier :=
    isEmpty_emptyBordism_carrier (M := ExtendedSurface.empty.surface)
      (N := ExtendedSurface.empty.surface)
  have h1 := he n
  have h2 : IsEmpty (PointFilling.emptyFilling m).2.1.reverse.toBordismB.carrier := he m
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      ExtendedSurface.empty.surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_of_isEmpty _ _ 1
  obtain ⟨X, j₁, j₂, hX⟩ := ExtendedBordismB.exists_glued (PointFilling.emptyFilling n).2.1
    (PointFilling.emptyFilling m).2.1.reverse
  have hXe := ExtendedBordismB.isEmpty_carrier_of_isGluing hX
  refine ⟨X, ∅, j₁, j₂, hX, Set.ext fun x => isEmptyElim x,
    (isExtendedValue_iff_eq_kappa_zpow X _ _).2 ?_⟩
  obtain ⟨β, -, hw⟩ := hX.2
  rw [hw, Subsingleton.elim (BordismB.pullLagrangian _ _) ExtendedSurface.empty.lagrangian,
    LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic _ _ fun b _ b' _ => by
      rw [Subsingleton.elim b 0, map_zero, LinearMap.zero_apply], sub_zero]
  rfl

/-! ### The values at `p = 3` -/

section Three

variable {A : ℂˣ} (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3))
include hA

/-- At `p = 3` and `A = exp (π i / 3)` every value of every closed extended 3-manifold with every
framed link is `1`. -/
theorem eq_one_of_isExtendedValue_three {E E' : ExtendedSurface} {X : ExtendedBordismB E E'}
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier} {z : ℂ}
    (h : IsExtendedValue 3 A X L z) : z = 1 := by
  have hA' : (A : ℂ) = Complex.exp (Real.pi * Complex.I / (3 : ℕ)) := by exact_mod_cast hA
  have h3 : (A : ℂ) ^ 3 = -1 := by
    rw [hA, ← Complex.exp_nat_mul,
      show ((3 : ℕ) : ℂ) * (Real.pi * Complex.I / 3) = Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have htw : twistFactor A 1 = 1 := Units.ext (by simp [twistFactor, h3])
  have hsum : (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [Units.val_inv_eq_inv_val, hA, ← Complex.exp_neg,
      show (Real.pi : ℂ) * Complex.I / 3 = (Real.pi : ℂ) / 3 * Complex.I by ring]
    have hc := Complex.ofReal_cos (Real.pi / 3)
    rw [Real.cos_pi_div_three, Complex.cos, neg_mul] at hc
    push_cast at hc
    linear_combination (-2 : ℂ) * hc
  obtain ⟨-, -, n, U, v, -, -, -, hval, rfl⟩ := h
  rw [kappa_three_of_coe_eq A hA', one_zpow, one_mul]
  refine Finset.prod_eq_one fun i _ => ?_
  obtain ⟨oU, Λ, -, -, D, o, f, c, -, hi⟩ := hval i
  rw [hi, pairDiagramValue, eta_three_of_coe_eq A hA', kappa_three_of_coe_eq A hA', one_pow,
    one_zpow, one_mul, one_mul, LinkPoly.multiBracketAt_eq_prod_eval_one A hsum]
  refine Finset.prod_eq_one fun a _ => ?_
  split <;> simp [twistedColor_levelColours_three, htw]

/-- At `p = 3` and `A = exp (π i / 3)` the invariant `θ_p` has at most one value. -/
theorem hasUniqueValues_three : HasUniqueValues 3 A := fun _ _ _ _ _ _ h h' =>
  (eq_one_of_isExtendedValue_three hA h).trans (eq_one_of_isExtendedValue_three hA h').symm

/-- The number `exp (π i / 3)` is a primitive sixth root of unity. -/
theorem isPrimitiveRoot_three : IsPrimitiveRoot (A : ℂ) (2 * 3) := by
  have h := Complex.isPrimitiveRoot_exp 6 (by norm_num)
  rwa [show 2 * Real.pi * Complex.I / (6 : ℕ) = Real.pi * Complex.I / 3 by push_cast; ring,
    ← hA] at h

end Three

end FurtherTheorems.IntegralForm

end
