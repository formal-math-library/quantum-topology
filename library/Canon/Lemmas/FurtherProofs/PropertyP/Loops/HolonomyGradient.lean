/-
Slice terms which are gradients of holonomy perturbations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Cylinder

/-!
# Slice terms as holonomy perturbations

The term of a layer of closed loops is the gradient of a holonomy perturbation, and so are all
finite combinations of such terms.  A slice term lives on the connections of a twisted bundle only,
and a perturbation on those of the trivial bundle of the covering: for closed loops the formula of
the term makes sense there too.

## Main definitions

* `FurtherProofs.PropertyP.SliceTerm.IsHolonomyGradient S`: the term `S` is the gradient of a
  combination of cylinder functions.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.IsHolonomyGradient.exists_gradient_eq`: the perturbation.
* `FurtherProofs.PropertyP.LoopLayer.isHolonomyGradient_sliceTerm`,
  `FurtherProofs.PropertyP.LoopLayer.isHolonomyGradient_oddTerm`: the terms of layers.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FurtherProofs.PropertyP

section Restrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}

/-- The twist of a subgroup. -/
theorem IsTwist.restrict {ι : Type*} {e : ι → (x : N) → TangentSpace I x} (ht : IsTwist e q)
    (K : Subgroup G) : IsTwist e fun g : K => q g where
  contMDiff_smul g := ht.contMDiff_smul g
  eq_one_of_smul_eq g x h := Subtype.ext (ht.eq_one_of_smul_eq g x h)
  mfderiv_smul g := ht.mfderiv_smul g
  norm_eq_one g := ht.norm_eq_one g
  mul g h := ht.mul g h

variable [IsManifold I ∞ N] {e : Fin 3 → (x : N) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}

/-- A layer of closed loops for a subgroup. -/
def LoopLayer.restrict (L : LoopLayer he q) (ht : IsTwist e q)
    (hL : ∀ x ∈ L.region, L.flow 1 x = x) (K : Subgroup G) : LoopLayer he fun g : K => q g :=
  { L with
    exists_flow_one := fun hx => ⟨1, by rw [one_smul, hL _ hx], ht.commute_one⟩
    smul_mem := fun g => L.smul_mem g
    flow_smul := fun g => L.flow_smul g
    weight_smul := fun g => L.weight_smul g }

end Restrict

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} [MeasurableSpace N] [BorelSpace N]

/-- The slice term is, at all connections of the twisted bundle, the gradient of a combination of
cylinder functions. -/
def SliceTerm.IsHolonomyGradient (S : SliceTerm f.isFrame q) : Prop :=
  ∃ F ∈ cylinderFunctions f, ∀ A, IsConnection (𝓡 3) q A → IsGradient f F A (S.toFun A)

namespace SliceTerm.IsHolonomyGradient

variable {S S' : SliceTerm f.isFrame q}

theorem smul (hS : S.IsHolonomyGradient) (c : ℝ) : (c • S).IsHolonomyGradient := by
  obtain ⟨F, hF, h⟩ := hS
  exact ⟨c • F, Submodule.smul_mem _ c hF, fun A hA => isGradient_smul c (h A hA)⟩

variable [CompactSpace N]

theorem add (hS : S.IsHolonomyGradient) (hS' : S'.IsHolonomyGradient) :
    (S + S').IsHolonomyGradient := by
  obtain ⟨F, hF, h⟩ := hS
  obtain ⟨F', hF', h'⟩ := hS'
  exact ⟨F + F', Submodule.add_mem _ hF hF', fun A hA => isGradient_add (h A hA) (h' A hA)⟩

theorem sum {κ : Type*} {s : Finset κ} {S : κ → SliceTerm f.isFrame q}
    (h : ∀ k ∈ s, (S k).IsHolonomyGradient) : (SliceTerm.sum s S).IsHolonomyGradient := by
  classical
  choose! F hF hS using h
  refine ⟨∑ k ∈ s, F k, Submodule.sum_mem _ hF, fun A hA => ?_⟩
  have h1 : ∀ t ⊆ s, IsGradient f (∑ k ∈ t, F k) A (∑ k ∈ t, (S k).toFun A) := fun t => by
    induction t using Finset.induction_on with
    | empty => exact fun _ => isGradient_zero
    | insert k t hk ih =>
      intro ht
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      exact isGradient_add (hS k (ht (Finset.mem_insert_self k t)) A hA)
        (ih ((Finset.subset_insert k t).trans ht))
  rw [sum_toFun]
  exact h1 s subset_rfl

variable [T2Space N]

/-- **The perturbation** whose gradient is the term. -/
theorem exists_gradient_eq (hS : S.IsHolonomyGradient) :
    ∃ (P : PerturbationFamily f) (π : P.Element), ∀ A, IsConnection (𝓡 3) q A →
      P.gradient π A = S.toFun A := by
  obtain ⟨F, hF, h⟩ := hS
  obtain ⟨P, π, hP⟩ := PropertyP.exists_gradient_eq hF
  exact ⟨P, π, fun A hA => hP A _ (fun a => ⟨(hA a).1, (hA a).2.1⟩) (h A hA)⟩

end SliceTerm.IsHolonomyGradient

namespace LoopLayer

variable [CompactSpace N] [T2Space N] (L : LoopLayer f.isFrame q) (ht : IsTwist f.toFun q)
  (hL : ∀ x ∈ L.region, L.flow 1 x = x)
include hL

/-- **The term of a layer** of closed loops. -/
theorem isHolonomyGradient_sliceTerm : (L.sliceTerm ht).IsHolonomyGradient := by
  rcases eq_or_ne L.speed 0 with hs | hs
  · refine ⟨0, Submodule.zero_mem _, fun A hA => ?_⟩
    have h : (L.sliceTerm ht).toFun A = 0 := funext fun i => funext fun x => by
      have h1 : L.along A x = 0 := funext fun s => by simp [along, hs]
      have h2 : (L.holonomy A x).im = 0 := by
        rw [holonomy, h1, transport_const_zero, Quaternion.im_one]
      refine (if_congr Iff.rfl ((congrArg _ h2).trans (smul_zero _)) rfl).trans ?_
      exact ite_self _
    rw [h]
    exact isGradient_zero
  · set K : Subgroup G := ⊥
    have hq : ∀ A : Form N, InstantonFloer.Closed.IsConnection A →
        IsConnection (𝓡 3) (fun g : K => q g) A := fun A hA a => ⟨(hA a).1, (hA a).2, fun g x => by
      obtain rfl := Subsingleton.elim g 1
      rw [one_smul]
      show _ = q 1 * A a x * (q 1)⁻¹
      rw [(ht.commute_one _).eq, mul_inv_cancel_right₀ (ht.ne_zero 1)]⟩
    exact ⟨_, Submodule.smul_mem _ L.speed⁻¹ ((L.restrict ht hL K).mem_cylinderFunctions hL hs
      (fun g => ht.ne_zero g) hq), fun A hA => (L.restrict ht hL K).isGradient_sliceTerm hs hq
        (ht.restrict K) fun a => ⟨(hA a).1, (hA a).2.1⟩⟩

omit [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N] in
theorem flow_natCast (k : ℕ) {x : N} (hx : x ∈ L.region) : L.flow k x = x := by
  induction k with
  | zero => rw [Nat.cast_zero, L.flow_zero hx]
  | succ k ih => rw [Nat.cast_succ, L.flow_add _ _ hx, hL x hx, ih]

/-- **The odd terms of a layer** of closed loops. -/
theorem isHolonomyGradient_oddTerm (c : ℕ →₀ ℝ) : (L.oddTerm ht c).IsHolonomyGradient :=
  .sum fun k _ => .smul ((L.iterate ht k).isHolonomyGradient_sliceTerm ht fun x hx =>
    (congrArg (L.flow · x) (mul_one (k : ℝ))).trans (L.flow_natCast hL k hx)) (c k)

end LoopLayer

end FurtherProofs.PropertyP
