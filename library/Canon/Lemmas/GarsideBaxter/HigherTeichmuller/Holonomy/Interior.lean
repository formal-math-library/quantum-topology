/-
Holonomies of hyperbolic structures of compact surfaces with or without boundary.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Deck
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.TopManifold.CollarInterior

/-!
# Holonomies of compact surfaces

A complete hyperbolic metric of finite area on the interior of a compact surface has a holonomy,
which identifies the fundamental group of the surface with the group of deck transformations.

## Main statements

* `FurtherNotions.exists_isHyperbolicHolonomy_of_isFiniteAreaUniformization`
* `FurtherNotions.IsHyperbolicHolonomy.exists_deck`
* `FurtherNotions.IsHyperbolicHolonomy.isDiscreteFaithful`
-/

open scoped MatrixGroups UpperHalfPlane unitInterval
open Topology Matrix TopManifold FundamentalGroup

namespace FurtherNotions

/-- The inclusion of the interior of a compact manifold with boundary. -/
def interiorIncl (n : ℕ) [NeZero n] (X : Type*) [TopologicalSpace X] :
    C(↥(boundary n X)ᶜ, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The interior of a compact manifold has the fundamental group of the manifold. -/
theorem bijective_map_interiorIncl {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (hX : IsTopologicalManifold n X) (x : ↥(boundary n X)ᶜ) :
    Function.Bijective (FundamentalGroup.map (interiorIncl n X) x) := by
  obtain ⟨G, hG0, hG1, hG⟩ := exists_push_off_boundary hX
  let r : C(X, ↥(boundary n X)ᶜ) := ⟨fun y => ⟨G (y, 1), hG1 y⟩, by fun_prop⟩
  let e : ContinuousMap.HomotopyEquiv ↥(boundary n X)ᶜ X :=
    { toFun := interiorIncl n X
      invFun := r
      left_inv := ⟨ContinuousMap.Homotopy.symm
        { toFun := fun p => ⟨G (p.2, p.1), hG _ p.2.2 p.1⟩
          continuous_toFun := by fun_prop
          map_zero_left := fun y => Subtype.ext (hG0 y)
          map_one_left := fun y => rfl }⟩
      right_inv := ⟨ContinuousMap.Homotopy.symm
        { toFun := fun p => G (p.2, p.1)
          continuous_toFun := by fun_prop
          map_zero_left := hG0
          map_one_left := fun y => rfl }⟩ }
  exact FundamentalGroup.map_bijective_of_homotopyEquiv e x

variable {S : Type*} [TopologicalSpace S] {x₀ : S}

/-- Moving the loop `a l a⁻¹` back along the tail `a` gives the loop `l`. -/
theorem fundamentalGroupMulEquivOfPath_tail {x y : S} (a : Path x y) (l : Path y y) :
    fundamentalGroupMulEquivOfPath a (fromPath (.mk ((a.trans l).trans a.symm))) =
      fromPath (.mk l) := by
  rw [fundamentalGroupMulEquivOfPath_apply]
  show (Path.Homotopic.Quotient.mk a.symm).trans
    ((Path.Homotopic.Quotient.mk ((a.trans l).trans a.symm)).trans (.mk a)) = .mk l
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- A complete metric of finite area on the interior of a compact surface has a holonomy. -/
theorem exists_isHyperbolicHolonomy_of_isFiniteAreaUniformization [CompactSpace S]
    [PathConnectedSpace S] (hS : IsTopologicalManifold 2 S) (x₀ : S) {p : ℍ → ↥(boundary 2 S)ᶜ}
    (hp : Teichmuller.IsFiniteAreaUniformization p) :
    ∃ ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ), IsHyperbolicHolonomy ρ₀ := by
  obtain ⟨Δ, hΔ⟩ := hp.1
  obtain ⟨ψ, -, -, hval⟩ := exists_deckHom hΔ UpperHalfPlane.I
  let a : Path x₀ (p UpperHalfPlane.I : S) := PathConnectedSpace.somePath _ _
  let e := MulEquiv.ofBijective _ (bijective_map_interiorIncl hS (p UpperHalfPlane.I))
  refine ⟨(ψ.comp e.symm.toMonoidHom).comp (fundamentalGroupMulEquivOfPath a).toMonoidHom,
    ⟨p, hΔ.2.2.1.continuous⟩, UpperHalfPlane.I, a, hp, fun M c l hM hl => ?_⟩
  let l' : Path (p UpperHalfPlane.I) (p UpperHalfPlane.I) :=
    (c.map hΔ.2.2.1.continuous).cast (hM UpperHalfPlane.I).symm rfl
  have hl' : e (fromPath (.mk l')) = fromPath (.mk l) :=
    congrArg (fun q => fromPath (Path.Homotopic.Quotient.mk q))
      (Path.ext (funext fun t => (hl t).symm))
  show ψ (e.symm (fundamentalGroupMulEquivOfPath a _)) = _
  rw [fundamentalGroupMulEquivOfPath_tail, ← hl', e.symm_apply_apply]
  exact hval M c l' hM fun t => rfl

/-- **The deck transformations of a hyperbolic structure.**  The holonomy of a hyperbolic structure
of a compact surface is injective, its image is the group of deck transformations, and every loop is
given by the lift of a loop of the interior. -/
theorem IsHyperbolicHolonomy.exists_deck [CompactSpace S] (hS : IsTopologicalManifold 2 S)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h : IsHyperbolicHolonomy ρ₀) :
    Function.Injective ρ₀ ∧
      ∃ (p : C(ℍ, ↥(boundary 2 S)ᶜ)) (Δ : Subgroup SL(2, ℝ)) (z₀ : ℍ) (a : Path x₀ (p z₀ : S)),
        Teichmuller.IsFiniteAreaUniformization p ∧ Teichmuller.IsUniformization Δ p ∧
        ρ₀.range = Δ.map (QuotientGroup.mk' _) ∧
        ∀ γ, ∃ M ∈ Δ, ∃ (c : Path (M • z₀) z₀) (l : Path (p z₀ : S) (p z₀)),
          (∀ t, l t = p (c t)) ∧ γ = fromPath (.mk ((a.trans l).trans a.symm)) ∧ ρ₀ γ = M := by
  obtain ⟨p, z₀, a, hp, hρ⟩ := h
  obtain ⟨Δ, hΔ⟩ := hp.1
  obtain ⟨ψ, hψ, hrange, hval⟩ := exists_deckHom hΔ z₀
  let e := MulEquiv.ofBijective _ (bijective_map_interiorIncl hS (p z₀))
  let E := (fundamentalGroupMulEquivOfPath a).trans e.symm
  have key : ∀ γ, ∃ M ∈ Δ, ∃ (c : Path (M • z₀) z₀) (l : Path (p z₀ : S) (p z₀)),
      (∀ t, l t = p (c t)) ∧ γ = fromPath (.mk ((a.trans l).trans a.symm)) ∧ ρ₀ γ = M ∧
        ψ (E γ) = M := by
    intro γ
    have hmem : ψ (E γ) ∈ ψ.range := ⟨_, rfl⟩
    rw [hrange] at hmem
    obtain ⟨M, hMΔ, hM⟩ := hmem
    have hpM := (forall_apply_smul_iff hΔ M).2 (.inl hMΔ)
    let c : Path (M • z₀) z₀ := (PathConnectedSpace.joined _ _).somePath
    let l' : Path (p z₀) (p z₀) := (c.map p.continuous).cast (hpM z₀).symm rfl
    let l : Path (p z₀ : S) (p z₀) := l'.map continuous_subtype_val
    have hl' : fromPath (.mk l') = E γ := hψ ((hval M c l' hpM fun t => rfl).trans hM)
    have hγ : γ = fromPath (.mk ((a.trans l).trans a.symm)) := by
      apply (fundamentalGroupMulEquivOfPath a).injective
      rw [fundamentalGroupMulEquivOfPath_tail]
      exact (e.apply_symm_apply (fundamentalGroupMulEquivOfPath a γ)).symm.trans
        (congrArg e hl'.symm)
    exact ⟨M, hMΔ, c, l, fun t => rfl, hγ, hγ ▸ hρ M c l hpM fun t => rfl, hM.symm⟩
  have hE : ∀ γ, ρ₀ γ = ψ (E γ) := fun γ => by
    obtain ⟨M, -, c, l, -, -, h1, h2⟩ := key γ
    rw [h1, h2]
  refine ⟨fun γ δ hγδ => E.injective (hψ ?_), p, Δ, z₀, a, hp, hΔ, ?_, fun γ => ?_⟩
  · rw [← hE, ← hE, hγδ]
  · rw [← hrange]
    ext x
    constructor
    · rintro ⟨γ, rfl⟩
      exact ⟨E γ, (hE γ).symm⟩
    · rintro ⟨δ, rfl⟩
      exact ⟨E.symm δ, by rw [hE, E.apply_symm_apply]⟩
  · obtain ⟨M, hM, c, l, h1, h2, h3, -⟩ := key γ
    exact ⟨M, hM, c, l, h1, h2, h3⟩

/-- The holonomy of a hyperbolic structure of a compact surface is discrete and faithful. -/
theorem IsHyperbolicHolonomy.isDiscreteFaithful [CompactSpace S] (hS : IsTopologicalManifold 2 S)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h : IsHyperbolicHolonomy ρ₀) :
    FockGoncharov.IsDiscreteFaithful ρ₀ := by
  obtain ⟨hinj, p, Δ, -, -, -, hΔ, hr, -⟩ := h.exists_deck hS
  exact ⟨hinj, hr ▸ discreteTopology_map_mk hΔ⟩

end FurtherNotions
