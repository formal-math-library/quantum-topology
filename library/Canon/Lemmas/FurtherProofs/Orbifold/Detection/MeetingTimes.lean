/-
The times at which slice terms have the same values on two paths of connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantDivergence

/-!
# Common values of slice terms

Two paths of connections over a closed orbifold of dimension three run against the gradients of the
Chern-Simons function with multiples of a given perturbation.  The functions of slice terms, which
tell one-forms apart, tell their velocities apart where the multiples differ.  So these functions
agree at countably many pairs of times only.  Likewise they agree at countably many times only if
one path runs backwards.

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.IsMeetingRelation`: relations of the times of two paths which
  slice terms do not see.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsMeetingRelation.countable`: **different multiples**.
* `FurtherProofs.Orbifold.SliceTerm.IsMeetingRelation.countable_sub`: **reversed paths**.
-/

open scoped Quaternion Topology RealInnerProductSpace Manifold
open Set Filter MeasureTheory
open FurtherProofs.InstantonKnot (pathVelocity)

namespace FurtherProofs.Orbifold.SliceTerm

section Plane

/-- A set of isolated points is countable. -/
private theorem countable_of_isolated {V : Type*} [TopologicalSpace V] [SecondCountableTopology V]
    {Z : Set V} (h : ∀ x ∈ Z, ∀ᶠ y in 𝓝[≠] x, y ∉ Z) : Z.Countable :=
  (HereditarilyLindelofSpace.isLindelof Z).countable (discreteTopology_subtype_iff.2 fun x hx => by
    rw [← disjoint_iff, disjoint_principal_right]
    exact h x hx)

/-- Pairs of real functions with independent derivatives have isolated common values. -/
private theorem eventually_ne_of_hasDerivAt {f₁ f₂ g₁ g₂ : ℝ → ℝ} {t s a₁ a₂ b₁ b₂ : ℝ}
    (hf₁ : HasDerivAt f₁ a₁ t) (hf₂ : HasDerivAt f₂ a₂ t) (hg₁ : HasDerivAt g₁ b₁ s)
    (hg₂ : HasDerivAt g₂ b₂ s) (h : a₁ * b₂ - b₁ * a₂ ≠ 0) :
    ∀ᶠ p in 𝓝[≠] (t, s), f₁ p.1 = g₁ p.2 → f₂ p.1 ≠ g₂ p.2 := by
  have h1 {f g : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f a t) (hg : HasDerivAt g b s) :
      HasFDerivAt (fun p : ℝ × ℝ => f p.1 - g p.2)
        (a • ContinuousLinearMap.fst ℝ ℝ ℝ - b • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, s) :=
    (HasDerivAt.comp_hasFDerivAt (t, s) hf hasFDerivAt_fst).sub
      (HasDerivAt.comp_hasFDerivAt (t, s) hg hasFDerivAt_snd)
  refine (((h1 hf₁ hg₁).prodMk (h1 hf₂ hg₂)).eventually_ne (c := 0) ?_).mono fun p hp h2 h3 =>
    hp (Prod.ext (sub_eq_zero.2 h2) (sub_eq_zero.2 h3))
  refine (LinearMap.exists_antilipschitzWith _ (LinearMap.ker_eq_bot'.2 fun p hp => ?_)).imp
    fun C => And.right
  have h2 : a₁ * p.1 - b₁ * p.2 = 0 := congrArg Prod.fst hp
  have h3 : a₂ * p.1 - b₂ * p.2 = 0 := congrArg Prod.snd hp
  exact Prod.ext ((mul_eq_zero.1 (by linear_combination b₂ * h2 - b₁ * h3)).resolve_left h)
    ((mul_eq_zero.1 (by linear_combination a₂ * h2 - a₁ * h3)).resolve_left h)

end Plane

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame (𝓡 3) X 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {𝓣 : Set (SliceTerm F)} {a c : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {α γ : ℝ → ℝ}
  {s s' : Set ℝ} {r : ℝ → ℝ → Prop}

/-- The slice terms in `𝓣` tell coclosed one-forms at the connections of the path `a` apart.  At
times with the relation `r` their functions have the same values on the paths `a` and `c`, and the
same derivatives along the gradients of all multiples of `S`. -/
structure IsMeetingRelation (S : SliceTerm F) (𝓣 : Set (SliceTerm F))
    (a c : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (s s' : Set ℝ) (r : ℝ → ℝ → Prop) : Prop where
  exists_ne_zero {t : ℝ} {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : t ∈ s → F.IsConnection b →
    F.covDivergence (a t) b = 0 → b ≠ 0 → ∃ P ∈ 𝓣, ∫ x, ⟪P.toFun (a t) x, b x⟫ ∂T.volume ≠ 0
  function_eq {t t' : ℝ} {P : SliceTerm F} : t ∈ s → t' ∈ s' → r t t' → P ∈ 𝓣 →
    P.function (a t) = P.function (c t')
  integral_eq {t t' : ℝ} {P : SliceTerm F} (q : ℝ) : t ∈ s → t' ∈ s' → r t t' → P ∈ 𝓣 →
    ∫ x, ⟪P.toFun (a t) x, (q • S).gradient (a t) x⟫ ∂T.volume =
      ∫ x, ⟪P.toFun (c t') x, (q • S).gradient (c t') x⟫ ∂T.volume

/-- The derivative of the function of a term along a path which runs against a gradient. -/
private theorem hasDerivAt_function_path {P : SliceTerm F} {t : ℝ} (ha : F.IsConnectionPath a)
    (hv : ∀ x, pathVelocity a t x = -S.gradient (a t) x) : HasDerivAt (fun s => P.function (a s))
      (-∫ x, ⟪P.toFun (a t) x, S.gradient (a t) x⟫ ∂T.volume) t := by
  refine (P.hasDerivAt_function t ha).congr_deriv ?_
  rw [← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h1 := hv x
  rw [pathVelocity] at h1
  simp only [h1, inner_neg_right]

namespace IsMeetingRelation

variable [CompactSpace X] [T2Space X] (h : S.IsMeetingRelation 𝓣 a c s s' r)
  (ha : F.IsConnectionPath a) (hc : F.IsConnectionPath c)
  (hva : ∀ t ∈ s, ∀ x, pathVelocity a t x = -(α t • S).gradient (a t) x)
  (hvc : ∀ t ∈ s', ∀ x, pathVelocity c t x = -(γ t • S).gradient (c t) x)
include h ha hc hva hvc

/-- Two paths which run against different combinations of the gradients have common values at
countably many times where the gradients are independent. -/
theorem countable : {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ s' ∧ α p.1 ≠ γ p.2 ∧
    LinearIndependent ℝ ![S.gradient (a p.1), S.toFun (a p.1)] ∧ r p.1 p.2}.Countable := by
  refine countable_of_isolated fun ⟨t, t'⟩ ⟨ht, ht', hne, hli, hr⟩ => ?_
  have hat := ha.isConnection t
  set v := fun q : ℝ => (q • S).gradient (a t)
  have hv (q : ℝ) : v q = S.gradient (a t) + (q - 1) • S.toFun (a t) := funext fun x => by
    ext i : 1
    show _ + q • S.toFun (a t) x i = _ + S.toFun (a t) x i + (q - 1) • S.toFun (a t) x i
    rw [sub_smul, one_smul, add_assoc, add_sub_cancel]
  have hvs (q : ℝ) : F.IsConnection (v q) := (q • S).isConnection_gradient hat
  have hvd (q : ℝ) (x : X) : F.covDivergence (a t) (v q) x = 0 := (q • S).divergence_gradient hat x
  have hli := LinearIndependent.pair_iff.1 hli
  obtain ⟨P₁, hP₁, h1⟩ := h.exists_ne_zero ht (hvs (α t))
    (funext (hvd _)) fun h2 => one_ne_zero (hli 1 (α t - 1) (by rw [one_smul, ← hv, h2])).1
  set J := fun (P : SliceTerm F) (q : ℝ) => ∫ y, ⟪P.toFun (a t) y, v q y⟫ ∂T.volume
  have hd (m q : ℝ) (x : X) : F.forms.IsDiffAt (m • v q) x :=
    ((hvs q).1.const_smul m).isDiffAt x
  obtain ⟨P₂, hP₂, h2⟩ := h.exists_ne_zero ht
    (b := J P₁ (α t) • v (γ t') - J P₁ (γ t') • v (α t))
    ⟨((hvs _).1.const_smul _).sub ((hvs _).1.const_smul _), fun x i => by simp [(hvs _).2 x i]⟩
    (funext fun x => by
      rw [QuaternionBundle.covDivergence_sub (hd _ _ x) (hd _ _ x),
        QuaternionBundle.covDivergence_smul ((hvs _).1.isDiffAt x),
        QuaternionBundle.covDivergence_smul ((hvs _).1.isDiffAt x), hvd, hvd, smul_zero, smul_zero,
        sub_zero]
      rfl)
    fun h2 => by
      have h3 := hli (J P₁ (α t) - J P₁ (γ t'))
        (J P₁ (α t) * (γ t' - 1) - J P₁ (γ t') * (α t - 1)) (by
          rw [← h2, hv, hv]
          module)
      refine mul_ne_zero h1 (sub_ne_zero.2 hne) ?_
      linear_combination (α t - 1) * h3.1 - h3.2
  have h3 (P : SliceTerm F) (q : ℝ) := P.integrable_inner hat (hvs q)
  have h4 : J P₁ (α t) * J P₂ (γ t') - J P₁ (γ t') * J P₂ (α t) ≠ 0 := by
    convert h2 using 1
    simp only [Pi.sub_apply, Pi.smul_apply, inner_sub_right, inner_smul_right]
    rw [integral_sub ((h3 _ _).const_mul _) ((h3 _ _).const_mul _), integral_const_mul,
      integral_const_mul]
  have h5 (P : SliceTerm F) := hasDerivAt_function_path (P := P) ha (hva t ht)
  have h6 {P : SliceTerm F} (hP : P ∈ 𝓣) :
      HasDerivAt (fun s => P.function (c s)) (-J P (γ t')) t' :=
    (hasDerivAt_function_path hc (hvc t' ht')).congr_deriv
      (congrArg Neg.neg (h.integral_eq (γ t') ht ht' hr hP).symm)
  refine (eventually_ne_of_hasDerivAt (h5 P₁) (h5 P₂) (h6 hP₁) (h6 hP₂) ?_).mono fun p hp hp' => ?_
  · rw [neg_mul_neg, neg_mul_neg]
    exact h4
  · obtain ⟨h7, h8, -, -, h9⟩ := hp'
    exact hp (h.function_eq h7 h8 h9 hP₁) (h.function_eq h7 h8 h9 hP₂)

/-- Two paths of which one runs against the gradient and the other along it have common values at
countably many times. -/
theorem countable_sub (L : ℝ) : {t : ℝ | t ∈ s ∧ L - t ∈ s' ∧ α t = γ (L - t) ∧
    pathVelocity a t ≠ 0 ∧ r t (L - t)}.Countable := by
  refine countable_of_isolated fun t ⟨ht, ht', heq, hne, hr⟩ => ?_
  have hat := ha.isConnection t
  obtain ⟨P, hP, h1⟩ := h.exists_ne_zero ht ((α t • S).isConnection_gradient hat)
    (funext ((α t • S).divergence_gradient hat))
    fun h1 => hne (funext fun x => (hva t ht x).trans (by rw [h1]; exact neg_zero))
  have h2 := hasDerivAt_function_path (P := P) ha (hva t ht)
  have h3 := hasDerivAt_function_path (P := P) hc (hvc _ ht')
  rw [← heq, ← h.integral_eq (α t) ht ht' hr hP] at h3
  refine ((h2.sub (h3.comp t ((hasDerivAt_id t).const_sub L))).eventually_ne (c := 0) ?_).mono
    fun t' h4 h5 => h4 (sub_eq_zero.2 (h.function_eq h5.1 h5.2.1 h5.2.2.2.2 hP))
  rw [mul_neg_one, neg_neg, ← neg_add', ← two_mul]
  exact neg_ne_zero.2 (mul_ne_zero two_ne_zero h1)

end IsMeetingRelation

end FurtherProofs.Orbifold.SliceTerm
