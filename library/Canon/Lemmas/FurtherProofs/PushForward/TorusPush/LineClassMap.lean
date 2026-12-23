/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.CircleInvariant
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.FieldPush

/-!
# Push-forward of the classes of a compact space times a class of a representation

Frames over `W × X`, for a representation `W` and a compact space `X` with trivial action, and a
line take the classes of `X` times a class of `W` to classes of sections.  If a circle acts on `X`
without fixed points by linear maps of the target, the classes that are constant along it go to
zero.

## Main definitions

* `KTheory.CompactOperatorBundle.linePush`: the push-forward.

## Main results

* `KTheory.CompactOperatorBundle.linePush_pull_eq_zero`: the classes that are constant along a
  circle.
-/

noncomputable section

open Topology InnerProductSpace
open scoped ZeroAtInfty OnePoint

namespace KTheory.CompactOperatorBundle

variable {K Z H P W X : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [TopologicalSpace Z] [MulAction K Z] [ContinuousSMul K Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction K P] {τ : CompactOperatorBundle K Z H P}
  [TopologicalSpace W] [T2Space W] [LocallyCompactSpace W] [MulAction K W] [ContinuousSMul K W]
  [TopologicalSpace X] [CompactSpace X] [MulAction K X] [T2Space Z] {J : W × X → Z}
  (hJ : IsOpenEmbedding J) {E : W × X → P} (hE : Continuous E) (hp : ∀ q, τ.proj (E q) = J q)
  {π : K → unitary (H →L[ℂ] H)} (hX : ∀ (k : K) (x : X), k • x = x)
  (hJk : ∀ (k : K) q, J (k • q) = k • J q) (hEk : ∀ (k : K) q, k • E q = τ.act (E (k • q)) (π k))
  {v₀ : H} {ν : K → ℂ} (hv₀ : ‖v₀‖ = 1) (hν : ∀ k, (π k : H →L[ℂ] H) v₀ = ν k • v₀)
  {b : equivariantK0 (onePointAction W (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)}
  (hb : equivariantK0.map (evalHom (∞ : OnePoint W))
    (evalInfty_onePointAction (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) b = 0)

/-- **The push-forward of the classes of `X`** times a class of `W`, along frames and a line. -/
def linePush : SpaceK K X →+ τ.sectionsAction.k0 :=
  (AlgAction.k0Map _ (isEquivariant_fieldPush hJ hE hp hX hJk hEk)).comp
    (((AlgAction.trivialAction K _).thomHom hb).comp
      (AlgAction.ofUnital (lineField X hv₀ hν) (AlgAction.apply_trivialAction _)))

/-- The functions on `W` with values in the functions on `Y`, pulled back to `X`, times the
projection on the line. -/
def pullField {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (f : C(X, Y)) :
    C₀(W, C(Y, ℂ)) →ₙₐ[ℂ] C₀(W, CommutingFields X π) :=
  ZeroAtInftyContinuousMap.mapValues W
    ((lineField X hv₀ hν).comp (ContinuousMap.compRightAlgHom ℂ ℂ f).toNonUnitalAlgHom)
      ((continuous_lineField hv₀ hν).comp (ContinuousMap.continuous_precomp f))

include hX hJk hEk in
omit [T2Space W] in
/-- It is equivariant. -/
theorem isEquivariant_pullField {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (f : C(X, Y)) :
    ((AlgAction.trivialAction K C(Y, ℂ)).zeroAtInftySpace W).IsEquivariant τ.sectionsAction
      ((fieldPush hJ hE hp).comp (pullField hv₀ hν f)) := fun k F =>
  isEquivariant_fieldPush hJ hE hp hX hJk hEk k (pullField hv₀ hν f F)

/-- The push-forward of a pull-back. -/
theorem linePush_pull {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (f : C(X, Y))
    (u : SpaceK K Y) :
    linePush hJ hE hp hX hJk hEk hv₀ hν hb (SpaceK.pull f u) =
      AlgAction.k0Map _ (isEquivariant_pullField hJ hE hp hX hJk hEk hv₀ hν f)
        ((AlgAction.trivialAction K C(Y, ℂ)).thomHom hb
          (AlgAction.ofUnital (NonUnitalAlgHom.id ℂ _) (AlgAction.apply_trivialAction _) u)) := by
  let g := (lineField X hv₀ hν).comp (ContinuousMap.compRightAlgHom ℂ ℂ f).toNonUnitalAlgHom
  have hg : (AlgAction.trivialAction K C(Y, ℂ)).IsEquivariant
      (AlgAction.trivialAction K (CommutingFields X π)) g := fun _ _ => rfl
  have h₁ : AlgAction.ofUnital (α := AlgAction.trivialAction K _) (lineField X hv₀ hν)
      (AlgAction.apply_trivialAction _) (SpaceK.pull f u) =
        AlgAction.k0Map g hg
          (AlgAction.ofUnital (NonUnitalAlgHom.id ℂ _) (AlgAction.apply_trivialAction _) u) :=
    (AlgAction.ofUnital_map _ _ _ _ g (AlgAction.apply_trivialAction g) (fun _ => rfl) u).trans
      (AlgAction.k0Map_ofUnital _ _ g hg g (AlgAction.apply_trivialAction g) (fun _ => rfl) u).symm
  refine (congrArg (fun y => AlgAction.k0Map _ (isEquivariant_fieldPush hJ hE hp hX hJk hEk)
    ((AlgAction.trivialAction K _).thomHom hb y)) h₁).trans ?_
  rw [AlgAction.thomHom_k0Map hb hg ((continuous_lineField hv₀ hν).comp
    (ContinuousMap.continuous_precomp f)), AlgAction.k0Map_k0Map]
  rfl

end KTheory.CompactOperatorBundle

namespace KTheory.CompactOperatorBundle

variable {K B H P V W X Y : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [IsMulCommutative K] [ConnectedSpace K] [TopologicalSpace B] [T2Space B]
  [MulAction K B] [ContinuousSMul K B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction K P]
  {τ : CompactOperatorBundle K B H P} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContinuousSMul K V]
  [TopologicalSpace W] [T2Space W] [LocallyCompactSpace W] [MulAction K W] [ContinuousSMul K W]
  [TopologicalSpace X] [CompactSpace X] [MulAction K X] [TopologicalSpace Y] [CompactSpace Y]
  {J : W × X → B × V} (hJ : IsOpenEmbedding J) {E : W × X → P × V} (hE : Continuous E)
  (hp : ∀ q, (τ.prodSpace V).proj (E q) = J q) {π : K → unitary (H →L[ℂ] H)}
  (hX : ∀ (k : K) (x : X), k • x = x) (hJk : ∀ (k : K) q, J (k • q) = k • J q)
  (hEk : ∀ (k : K) q, k • E q = (τ.prodSpace V).act (E (k • q)) (π k))
  {v₀ : H} {ν : K → ℂ} (hv₀ : ‖v₀‖ = 1) (hν : ∀ k, (π k : H →L[ℂ] H) v₀ = ν k • v₀)
  {b : equivariantK0 (onePointAction W (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)}
  (hb : equivariantK0.map (evalHom (∞ : OnePoint W))
    (evalInfty_onePointAction (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) b = 0)

/-- **The classes that are constant along a circle** go to zero, if the circle acts without fixed
points by linear maps of the target. -/
theorem linePush_pull_eq_zero (ρ : Circle →* (V →L[ℝ] V))
    (hρ : Continuous fun q : Circle × V => ρ q.1 q.2)
    (hρk : ∀ s (k : K) v, ρ s (k • v) = k • ρ s v) (m : Circle → X → X)
    (hEm : ∀ s w x, E (w, m s x) = ((E (w, x)).1, ρ s (E (w, x)).2)) (hm : ∀ x, ∃ s, m s x ≠ x)
    (f : C(X, Y)) (hf : ∀ s x, f (m s x) = f x) (u : SpaceK K Y) :
    linePush hJ hE hp hX hJk hEk hv₀ hν hb (SpaceK.pull f u) = 0 := by
  have hJm : ∀ s w x, J (w, m s x) = ((J (w, x)).1, ρ s (J (w, x)).2) := fun s w x => by
    rw [← hp, hEm, ← hp]
    rfl
  rw [linePush_pull]
  refine k0Map_eq_zero_of_circle τ ρ hρ hρk _ (fun F p v s => ?_) (fun F p v hv => ?_) _
  · by_cases h : (τ.proj p, v) ∈ Set.range J
    · obtain ⟨⟨w, x⟩, hwx⟩ := h
      obtain ⟨u, hu⟩ := (τ.prodSpace V).exists_act_eq (E (w, x)) (p, v) ((hp _).trans hwx)
      have hs : (p, ρ s v) = (τ.prodSpace V).act (E (w, m s x)) u := by
        rw [hEm]
        exact Prod.ext (Prod.ext_iff.1 hu).1.symm (congrArg (ρ s) (Prod.ext_iff.1 hu).2.symm)
      rw [hs, ← hu]
      refine (Sections.isSection _).2.2.1 _ u |>.trans (Eq.trans ?_
        ((Sections.isSection _).2.2.1 _ u).symm)
      congr 2
      refine (fieldPush_frame hJ hE hp _ _).trans (Eq.trans ?_ (fieldPush_frame hJ hE hp _ _).symm)
      change F w (f (m s x)) • rankOne ℂ v₀ v₀ = F w (f x) • rankOne ℂ v₀ v₀
      rw [hf]
    · refine (fieldPush_eq_zero hJ hE hp _ ?_).trans (fieldPush_eq_zero hJ hE hp _
        (r := (p, v)) h).symm
      rintro ⟨⟨w, x⟩, hwx⟩
      refine h ⟨(w, m s⁻¹ x), ?_⟩
      rw [hJm, hwx]
      refine Prod.ext rfl ?_
      change ρ s⁻¹ (ρ s v) = v
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
      rfl
  · refine fieldPush_eq_zero hJ hE hp _ ?_
    rintro ⟨⟨w, x⟩, hwx⟩
    obtain ⟨s, hs⟩ := hm x
    refine hs (Prod.ext_iff.1 (hJ.injective (a₁ := (w, m s x)) (a₂ := (w, x)) ?_)).2
    rw [hJm, hwx]
    exact Prod.ext rfl (hv s)

end KTheory.CompactOperatorBundle

end
