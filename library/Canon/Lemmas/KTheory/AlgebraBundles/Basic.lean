/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.Twisting
import Canon.Lemmas.KTheory.AlgebraBundles.Automorphisms
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Equivariant bundles of algebras of compact operators

A `G`-equivariant bundle of algebras of compact operators over a `G`-space `X` is a family of
algebras with involution over the points of `X`, locally isomorphic to the constant family with
fibre `K(H)`, on which `G` acts continuously by isomorphisms of algebras.  The isomorphisms of
`K(H)` with its fibres form a principal bundle for the projective unitary group, the bundle of
frames.

## Main definitions

* `KTheory.IsCompactAlgebraBundle`: equivariant bundles of algebras of compact operators.
* `KTheory.IsCompactAlgebraBundle.frameBundle`: the structure of a twisting on their frames.
-/

noncomputable section

open Checks.CompactQuantumGroup Bundle Topology Set

namespace KTheory

section Frame

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace Y]

/-- A family of frames is continuous when its inverse is at each compact operator. -/
theorem Frame.continuous_of_inverse {φ : Y → Frame H}
    (h : ∀ T : compactOperators H, Continuous fun y => (φ y).inverse T) : Continuous φ := by
  refine Frame.continuous_iff_apply.2 fun K hK => continuous_iff_continuousAt.2 fun y =>
    tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have he : ∀ y', ‖(φ y').1 K - (φ y).1 K‖ = ‖K - (φ y').inverse ((φ y).1 K)‖ := fun y' => by
    rw [← (φ y').norm_apply (K - _), Frame.map_sub, Frame.apply_inverse]
  simp only [he]
  have hc : Continuous fun y' => ‖K - (φ y').inverse ((φ y).1 K)‖ :=
    (continuous_const.sub (h ⟨_, (φ y).isCompactOperator hK⟩)).norm
  refine hc.tendsto' y 0 ?_
  rw [(φ y).injective (((φ y).apply_inverse _)), sub_self, norm_zero]

end Frame

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A family `A` of complex algebras with involution over the points of a `G`-space `X`, whose total
space has a topology and an action of `G`, is a **`G`-equivariant bundle of algebras of compact
operators** with fibre `K(H)`: it is locally trivial as a bundle of algebras, and `G` acts
continuously by isomorphisms of algebras between the fibres. -/
structure IsCompactAlgebraBundle (G : Type*) {X : Type*} (H : Type*) (A : X → Type*)
    [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [∀ x, NonUnitalRing (A x)] [∀ x, Module ℂ (A x)] [∀ x, StarRing (A x)]
    [TopologicalSpace (TotalSpace (compactOperators H) A)]
    [MulAction G (TotalSpace (compactOperators H) A)] : Prop where
  /-- Near each point the bundle is isomorphic to the constant bundle of algebras. -/
  exists_trivialization (x : X) :
    ∃ e : Trivialization (compactOperators H) (π (compactOperators H) A), x ∈ e.baseSet ∧
      ∀ y ∈ e.baseSet, ∃ φ : A y ≃⋆ₐ[ℂ] compactOperators H, ∀ a, e ⟨y, a⟩ = (y, φ a)
  /-- Each element of `G` is an isomorphism of the fibre over `x` with that over `g x`. -/
  exists_smul_eq (g : G) (x : X) : ∃ φ : A x ≃⋆ₐ[ℂ] A (g • x),
    ∀ a, g • (⟨x, a⟩ : TotalSpace (compactOperators H) A) = ⟨g • x, φ a⟩
  /-- The action on the total space is continuous. -/
  continuous_smul : Continuous fun q : G × TotalSpace (compactOperators H) A => q.1 • q.2

namespace IsCompactAlgebraBundle

variable {A : X → Type*} [∀ x, NonUnitalRing (A x)] [∀ x, Module ℂ (A x)] [∀ x, StarRing (A x)]
  [TopologicalSpace (TotalSpace (compactOperators H) A)]
  [MulAction G (TotalSpace (compactOperators H) A)]
  (hA : IsCompactAlgebraBundle G H A)

include hA

/-- The projection of the total space is continuous. -/
theorem continuous_proj : Continuous (π (compactOperators H) A) :=
  continuous_iff_continuousAt.2 fun z => by
    obtain ⟨e, he, -⟩ := hA.exists_trivialization z.1
    exact e.continuousAt_proj (e.mem_source.2 he)

/-- The action lies over that on the base. -/
theorem proj_smul (g : G) (z : TotalSpace (compactOperators H) A) : (g • z).1 = g • z.1 := by
  obtain ⟨φ, hφ⟩ := hA.exists_smul_eq g z.1
  exact congrArg TotalSpace.proj (hφ z.2)

section Frames

variable [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {f : P → compactOperators H → TotalSpace (compactOperators H) A} (hf : IsEmbedding f)
  (hr : range f = {i | ∃ x, ∃ φ : compactOperators H ≃⋆ₐ[ℂ] A x, ∀ T, i T = ⟨x, φ T⟩})
  {proj : P → X} (hp : ∀ p T, (f p T).1 = proj p)

include hr hp in
omit hA [TopologicalSpace P] in
/-- In a trivialization, an isomorphism of `K(H)` with a fibre is the inverse of one frame. -/
theorem existsUnique_frame {e : Trivialization (compactOperators H) (π (compactOperators H) A)}
    (he : ∀ y ∈ e.baseSet, ∃ φ : A y ≃⋆ₐ[ℂ] compactOperators H, ∀ a, e ⟨y, a⟩ = (y, φ a)) {p : P}
    (h : proj p ∈ e.baseSet) : ∃! ψ : Frame H, ∀ T, e (f p T) = (proj p, ψ.restrict.symm T) := by
  obtain ⟨x, φ, hφ⟩ := hr.subset (mem_range_self p)
  obtain rfl : x = proj p := (congrArg TotalSpace.proj (hφ 0)).symm.trans (hp p 0)
  obtain ⟨χ, hχ⟩ := he _ h
  obtain ⟨ψ, hψ, huniq⟩ := Frame.existsUnique_restrict_eq (φ.trans χ).symm
  refine ⟨ψ, fun T => ?_, fun ψ' hψ' => huniq ψ' ?_⟩
  · rw [hφ, hχ]
    exact congrArg (Prod.mk _) (by rw [hψ]; rfl)
  · have h1 : ψ'.restrict.symm = φ.trans χ := StarAlgEquiv.ext fun T =>
      (congrArg Prod.snd (hψ' T)).symm.trans (by rw [hφ, hχ]; rfl)
    rw [← h1]
    rfl

include hA hf hr hp in
omit [MulAction G P] in
/-- **The bundle of frames is locally trivial:** over the domain of a trivialization the
isomorphisms of `K(H)` with the fibres are a product with the frames of the constant bundle. -/
theorem exists_frameHomeomorph
    {e : Trivialization (compactOperators H) (π (compactOperators H) A)}
    (he : ∀ y ∈ e.baseSet, ∃ φ : A y ≃⋆ₐ[ℂ] compactOperators H, ∀ a, e ⟨y, a⟩ = (y, φ a)) :
    ∃ Φ : proj ⁻¹' e.baseSet ≃ₜ e.baseSet × Frame H, (∀ p, ((Φ p).1 : X) = proj p.1) ∧
      ∀ p T, e (f p.1 T) = (proj p.1, (Φ p).2.restrict.symm T) := by
  choose ψ hψ hψ' using fun p : proj ⁻¹' e.baseSet => existsUnique_frame hr hp he p.2
  have hproj : Continuous proj := by
    have h : proj = fun p => (f p 0).1 := funext fun p => (hp p 0).symm
    rw [h]
    exact hA.continuous_proj.comp ((continuous_apply 0).comp hf.continuous)
  -- the point of the bundle of frames with given coordinates
  have hq : ∀ q : e.baseSet × Frame H, ∃ p : P,
      ∀ T, f p T = e.toOpenPartialHomeomorph.symm (q.1, q.2.restrict.symm T) := fun q => by
    obtain ⟨χ, hχ⟩ := he _ q.1.2
    have h : (fun T => e.toOpenPartialHomeomorph.symm ((q.1 : X), q.2.restrict.symm T)) ∈
        range f := by
      rw [hr]
      refine ⟨q.1, q.2.restrict.symm.trans χ.symm, fun T => ?_⟩
      have h1 : e ⟨q.1, χ.symm (q.2.restrict.symm T)⟩ = (↑q.1, q.2.restrict.symm T) := by
        rw [hχ, StarAlgEquiv.apply_symm_apply]
      change e.toOpenPartialHomeomorph.symm _ = ⟨(q.1 : X), χ.symm (q.2.restrict.symm T)⟩
      rw [← h1]
      exact e.symm_apply_apply (e.mem_source.2 q.1.2)
    exact h.imp fun p hp T => congrFun hp T
  choose r hr' using hq
  have hrp : ∀ q, proj (r q) = q.1 := fun q => by
    rw [← hp _ 0, hr']
    exact e.proj_symm_apply' q.1.2
  have hrm : ∀ q, r q ∈ proj ⁻¹' e.baseSet := fun q => by
    rw [mem_preimage, hrp]
    exact q.1.2
  have hsrc : ∀ (p : proj ⁻¹' e.baseSet) T, f p.1 T ∈ e.source := fun p T =>
    e.mem_source.2 (((hp p.1 T).symm ▸ p.2 : (f p.1 T).1 ∈ e.baseSet))
  refine ⟨{
    toFun := fun p => (⟨proj p.1, p.2⟩, ψ p)
    invFun := fun q => ⟨r q, hrm q⟩
    left_inv := fun p => Subtype.ext (hf.injective (funext fun T => ?_))
    right_inv := fun q => Prod.ext (Subtype.ext (hrp q)) (hψ' _ _ fun T => ?_).symm
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun p => rfl, hψ⟩
  · rw [hr', ← e.symm_apply_apply (hsrc p T), hψ]
  · rw [hr', hrp]
    exact e.apply_symm_apply' q.1.2
  · refine ((hproj.comp continuous_subtype_val).subtype_mk _).prodMk
      (Frame.continuous_of_inverse fun T => ?_)
    have h : (fun p => (ψ p).inverse (T : H →L[ℂ] H)) = fun p => ((e (f p.1 T)).2 : H →L[ℂ] H) :=
      funext fun p => by rw [hψ, Frame.coe_restrict_symm_apply]
    rw [h]
    exact continuous_subtype_val.comp (continuous_snd.comp (e.continuousOn.comp_continuous
      ((continuous_apply T).comp (hf.continuous.comp continuous_subtype_val)) fun p => hsrc p T))
  · refine (hf.continuous_iff.2 (continuous_pi fun T => ?_)).subtype_mk _
    change Continuous fun q => f (r q) T
    simp only [hr']
    refine e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((Frame.continuous_inverse continuous_snd T.2).subtype_mk _)) fun q => ?_
    exact e.mem_target.2 q.1.2

/-- **The bundle of frames of a bundle of algebras of compact operators** has the structure of a
twisting: a space `P` that is embedded by `f` as the space of the isomorphisms of `K(H)` with the
fibres. -/
def frameBundle [ContinuousSMul G X] {act : P → unitary (H →L[ℂ] H) → P}
    (ha : ∀ p (u : unitary (H →L[ℂ] H)) (S T : compactOperators H),
      (S : H →L[ℂ] H) = (u : H →L[ℂ] H) * T * star (u : H →L[ℂ] H) → f (act p u) T = f p S)
    (hs : ∀ (g : G) p T, f (g • p) T = g • f p T) : CompactOperatorBundle G X H P :=
  have hex : ∀ (u : unitary (H →L[ℂ] H)) (T : compactOperators H), ∃ S : compactOperators H,
      (S : H →L[ℂ] H) = (u : H →L[ℂ] H) * T * star (u : H →L[ℂ] H) := fun u T =>
    ⟨⟨_, (T.2.clm_comp (u : H →L[ℂ] H)).comp_clm (star (u : H →L[ℂ] H))⟩, rfl⟩
  { proj := proj
    continuous_proj := by
      have h : proj = fun p => (f p 0).1 := funext fun p => (hp p 0).symm
      rw [h]
      exact hA.continuous_proj.comp ((continuous_apply 0).comp hf.continuous)
    act := act
    act_one := fun p => hf.injective (funext fun T => ha p 1 T T (by
      rw [OneMemClass.coe_one, star_one, one_mul, mul_one]))
    act_mul := fun p u v => hf.injective (funext fun T => by
      obtain ⟨S, hS⟩ := hex v T
      obtain ⟨R, hR⟩ := hex u S
      rw [ha _ _ _ _ hS, ha _ _ _ _ hR, ha p (u * v) R T]
      rw [hR, hS, Submonoid.coe_mul, star_mul]
      simp only [mul_assoc])
    proj_act := fun p u => by
      obtain ⟨S, hS⟩ := hex u 0
      rw [← hp _ 0, ha _ _ _ _ hS, hp]
    exists_trivialization := fun x => by
      obtain ⟨e, hx, he⟩ := hA.exists_trivialization x
      obtain ⟨Φ, hΦ, hΦ'⟩ := hA.exists_frameHomeomorph hf hr hp he
      refine ⟨e.baseSet, e.open_baseSet, hx, Φ, hΦ, fun p u h =>
        Frame.eq_of_restrict_symm_apply_eq fun T => ?_⟩
      obtain ⟨S, hS⟩ := hex u T
      rw [Frame.restrict_act_symm_apply _ hS]
      have h1 := hΦ' ⟨act p.1 u, h⟩ T
      rw [ha _ _ _ _ hS, hΦ' p S] at h1
      exact (congrArg Prod.snd h1).symm
    proj_smul := fun g p => by rw [← hp _ 0, hs, hA.proj_smul, hp]
    smul_act := fun g p u => hf.injective (funext fun T => by
      obtain ⟨S, hS⟩ := hex u T
      rw [hs, ha _ _ _ _ hS, ha _ _ _ _ hS, hs])
    continuous_smul := hf.continuous_iff.2 (continuous_pi fun T => by
      change Continuous fun q : G × P => f (q.1 • q.2) T
      simp only [hs]
      exact hA.continuous_smul.comp (continuous_fst.prodMk
        ((continuous_apply T).comp (hf.continuous.comp continuous_snd)))) }

end Frames

end IsCompactAlgebraBundle

end KTheory

end
