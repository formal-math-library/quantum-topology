/-
Isomorphisms of Lee homology that follow the labels of the components of labelled codes.
-/
import Canon.Lemmas.Lee.Oriented
import Canon.Lemmas.Lee.Pattern
import Canon.Lemmas.Diagram.TrackedChain
import Canon.Khovanov.Rasmussen

/-!
# Maps of Lee homology and the labels of the components

Let `X` and `Y` be planar labelled codes that use the same labels.  An isomorphism of their Lee
homologies that intertwines the changes of labels along a map of arcs is monomial along a
bijection of the components (`KhovanovB.exists_isMonomialAlong_of_intertwines`); this bijection
respects the labels of the components that carry the arcs with darts, but it may permute the
components without crossings.  Composing with the isomorphism of a permutation of the components
without crossings gives an isomorphism that is monomial along the bijection of the components
given by the labels (`KhovanovB.exists_isMonomialAlong_label_of_intertwines`).
-/

namespace KhovanovB

open Diagram Diagram.PD

variable {D D' : PD} {ι : Type*}

/-- An exact pattern depends on the relation between the components only. -/
theorem IsExactPattern.congr {h : D.IsPlanar} {h' : D'.IsPlanar}
    {Φ : LeeHomology D →ₗ[ℚ] LeeHomology D'} {ρ ρ' : D.Component → D'.Component → Prop}
    (hΦ : IsExactPattern h h' Φ ρ) (hρ : ∀ C C', ρ C C' ↔ ρ' C C') : IsExactPattern h h' Φ ρ' := by
  have e : ρ = ρ' := funext fun C => funext fun C' => propext (hρ C C')
  rw [← e]
  exact hΦ

/-- Two labelled codes that use the same labels have the same components: the bijection that
respects the labels. -/
theorem exists_equiv_label {X Y : LabelledCode ι} (hr : Set.range X.label = Set.range Y.label) :
    ∃ γ : X.code.Component ≃ Y.code.Component, ∀ C, Y.label (γ C) = X.label C := by
  have hex : ∀ C, ∃ C', Y.label C' = X.label C := fun C => by
    have : X.label C ∈ Set.range Y.label := hr ▸ Set.mem_range_self C
    exact this
  choose g hg using hex
  refine ⟨Equiv.ofBijective g ⟨fun C C' hCC => X.label_injective ?_, fun C' => ?_⟩, hg⟩
  · rw [← hg C, ← hg C', hCC]
  · have : Y.label C' ∈ Set.range X.label := hr ▸ Set.mem_range_self C'
    obtain ⟨C, hC⟩ := this
    exact ⟨C, Y.label_injective ((hg C).trans hC)⟩

/-- A permutation of the components that fixes every component with a crossing is a permutation
of the components without crossings. -/
private theorem exists_perm_loops (π : Equiv.Perm D.Component)
    (hπ : ∀ d : D.Dart, π (D.componentOf d) = D.componentOf d) :
    ∃ σ : Equiv.Perm (Fin D.loops), ∀ l, π (D.loopComponent l) = D.loopComponent (σ l) := by
  have hcases : ∀ C : D.Component,
      (∃ d, C = D.componentOf d) ∨ ∃ l, C = D.loopComponent l := by
    rintro (q | l)
    · induction q using Quotient.ind with
      | _ d => exact Or.inl ⟨d, rfl⟩
    · exact Or.inr ⟨l, rfl⟩
  have hne : ∀ (d : D.Dart) (l : Fin D.loops), D.componentOf d ≠ D.loopComponent l :=
    fun d l h => Sum.inl_ne_inr h
  have hinj : Function.Injective D.loopComponent := fun a b h => Sum.inr_injective h
  have hπ' : ∀ d : D.Dart, π.symm (D.componentOf d) = D.componentOf d := fun d => by
    rw [Equiv.symm_apply_eq, hπ]
  have h1 : ∀ l : Fin D.loops, ∃ l' : Fin D.loops,
      π (D.loopComponent l) = D.loopComponent l' := fun l => by
    rcases hcases (π (D.loopComponent l)) with ⟨d, hd⟩ | ⟨l', hl'⟩
    · rw [← hπ d] at hd
      exact absurd (π.injective hd).symm (hne d l)
    · exact ⟨l', hl'⟩
  have h2 : ∀ l : Fin D.loops, ∃ l' : Fin D.loops,
      π.symm (D.loopComponent l) = D.loopComponent l' := fun l => by
    rcases hcases (π.symm (D.loopComponent l)) with ⟨d, hd⟩ | ⟨l', hl'⟩
    · rw [← hπ' d] at hd
      exact absurd (π.symm.injective hd).symm (hne d l)
    · exact ⟨l', hl'⟩
  choose f hf using h1
  choose g hg using h2
  refine ⟨⟨f, g, fun l => ?_, fun l => ?_⟩, hf⟩
  · have := hg (f l)
    rw [← hf l, Equiv.symm_apply_apply] at this
    exact (hinj this).symm
  · have := hf (g l)
    rw [← hg l, Equiv.apply_symm_apply] at this
    exact (hinj this).symm

/-- **From intertwined label changes to the labels of the components.**  Let `X` and `Y` be
planar labelled codes that use the same labels, and let `Φ` be an isomorphism of their Lee
homologies, filtered both ways, that intertwines the change of the label at `z` with the change
of the label at `φ z` for the arcs `z` of a set `S`.  Suppose that `S` contains every component
without crossings and, for every dart, an arc of its component whose image lies on the component
with the same label; and that every permutation of the components without crossings of `X` is
induced by a filtered automorphism of the Lee homology that permutes the changes of their labels
and commutes with the changes of the labels of the other arcs.  Then some filtered isomorphism
is monomial along the bijection of the components that respects the labels.  If moreover a
nonzero entry of `Φ` at a canonical class on the oriented state of `Y` only occurs for canonical
classes on the oriented state of `X`, this isomorphism sends some canonical class on the
oriented state of `X` to a nonzero multiple of one on the oriented state of `Y`. -/
theorem exists_isMonomialAlong_label_of_intertwines {X Y : LabelledCode ι}
    (hX : X.code.IsPlanar) (hY : Y.code.IsPlanar)
    (hr : Set.range X.label = Set.range Y.label)
    (Φ : LeeHomology X.code ≃ₗ[ℚ] LeeHomology Y.code) (φ : X.code.Edge → Y.code.Edge)
    (S : Set X.code.Edge)
    (hfilt : ∀ n v, v ∈ leeFiltration X.code X.orient n ↔ Φ v ∈ leeFiltration Y.code Y.orient n)
    (hΦ : ∀ z ∈ S, ∀ v, Φ (leeFlipH hX z v) = leeFlipH hY (φ z) (Φ v))
    (hdart : ∀ d : X.code.Dart, ∃ z ∈ S, X.code.edgeComponent z = X.code.componentOf d ∧
      Y.label (Y.code.edgeComponent (φ z)) = X.label (X.code.componentOf d))
    (hloop : ∀ l : Fin X.code.loops, Sum.inr l ∈ S)
    (hperm : ∀ σ : Equiv.Perm (Fin X.code.loops),
      ∃ Ψ : LeeHomology X.code ≃ₗ[ℚ] LeeHomology X.code,
        (∀ n v, v ∈ leeFiltration X.code X.orient n ↔ Ψ v ∈ leeFiltration X.code X.orient n) ∧
        (∀ (d : X.code.Dart) v, Ψ (leeFlipH hX (X.code.edgeOf d) v) =
          leeFlipH hX (X.code.edgeOf d) (Ψ v)) ∧
        ∀ (l : Fin X.code.loops) v, Ψ (leeFlipH hX (Sum.inr l) v) =
          leeFlipH hX (Sum.inr (σ l)) (Ψ v))
    (hor : ∀ (x : {x : EnhancedState X.code // x.IsAlternating})
      (y : {y : EnhancedState Y.code // y.IsAlternating}),
      leeCoordEquiv hY (Φ (leeCanonical hX x)) y ≠ 0 →
      y.1.state = Y.code.orientedState Y.orient → x.1.state = X.code.orientedState X.orient) :
    ∃ (Φ' : LeeHomology X.code ≃ₗ[ℚ] LeeHomology Y.code)
      (γ : X.code.Component ≃ Y.code.Component),
      (∀ n v, v ∈ leeFiltration X.code X.orient n ↔ Φ' v ∈ leeFiltration Y.code Y.orient n) ∧
      (∀ C, Y.label (γ C) = X.label C) ∧ IsMonomialAlong hX hY Φ'.toLinearMap γ ∧
      ∃ (x : {x : EnhancedState X.code // x.IsAlternating})
        (y : {y : EnhancedState Y.code // y.IsAlternating}) (c : ℚ),
        x.1.state = X.code.orientedState X.orient ∧ y.1.state = Y.code.orientedState Y.orient ∧
          c ≠ 0 ∧ Φ' (leeCanonical hX x) = c • leeCanonical hY y := by
  -- the bijection of the components along `φ`
  have hS : ∀ C : X.code.Component, ∃ z ∈ S, X.code.edgeComponent z = C := by
    rintro (q | l)
    · induction q using Quotient.ind with
      | _ d =>
        obtain ⟨z, hz, hzC, -⟩ := hdart d
        exact ⟨z, hz, hzC⟩
    · exact ⟨Sum.inr l, hloop l, rfl⟩
  obtain ⟨γφ, hγφ, hmono⟩ := exists_isMonomialAlong_of_intertwines hX hY Φ φ S hΦ hS
  -- the bijection of the components along the labels
  obtain ⟨γ, hγ⟩ := exists_equiv_label hr
  have hagree : ∀ d : X.code.Dart, γφ (X.code.componentOf d) = γ (X.code.componentOf d) := by
    intro d
    obtain ⟨z, hz, hzC, hlab⟩ := hdart d
    rw [← hzC, ← hγφ z hz]
    apply Y.label_injective
    rw [hlab, hγ, hzC]
  -- they differ by a permutation of the components without crossings
  obtain ⟨σ, hσ⟩ := exists_perm_loops (γ.trans γφ.symm) fun d => by
    rw [Equiv.trans_apply, Equiv.symm_apply_eq, hagree]
  obtain ⟨Ψ, hΨfilt, hΨdart, hΨloop⟩ := hperm σ
  obtain ⟨γσ, hγσ, hmonoσ⟩ := exists_isMonomialAlong_of_intertwines hX hX Ψ
    (Sum.map id σ) Set.univ (by
      rintro (q | l) - v
      · induction q using Quotient.ind with
        | _ d => exact hΨdart d v
      · exact hΨloop l v)
    (fun C => (X.code.isNumbering_edgeComponent.surjective C).imp fun z hz => ⟨trivial, hz⟩)
  have hγσ' : γσ = γ.trans γφ.symm := by
    ext C
    rcases C with q | l
    · induction q using Quotient.ind with
      | _ d =>
        have h1 := hγσ (X.code.edgeOf d) trivial
        have h2 : (γ.trans γφ.symm) (X.code.componentOf d) = X.code.componentOf d := by
          rw [Equiv.trans_apply, Equiv.symm_apply_eq, hagree]
        exact h1.symm.trans h2.symm
    · have h1 := hγσ (Sum.inr l) trivial
      exact h1.symm.trans (hσ l).symm
  have hcomp : IsMonomialAlong hX hY (Ψ.trans Φ).toLinearMap γ := by
    have hcomp := hmonoσ.comp hmono
    have hγeq : γσ.trans γφ = γ := by
      rw [hγσ']
      ext C
      simp
    rw [hγeq] at hcomp
    exact hcomp
  refine ⟨Ψ.trans Φ, γ, fun n v => (hΨfilt n v).trans (hfilt n (Ψ v)), hγ, hcomp, ?_⟩
  -- an alternating enhanced state on the oriented state of `Y` and the one that goes to it
  obtain ⟨y, hy⟩ := exists_isAlternating_orientedState hY Y.orient
  obtain ⟨x, c, hc, hxy⟩ := hcomp.exists_preimage y
  obtain ⟨βσ, hβσ, -⟩ := hmonoσ
  obtain ⟨c₁, hc₁, hx'⟩ := hβσ x
  have hx'' : Ψ (leeCanonical hX x) = c₁ • leeCanonical hX (βσ x) := hx'
  have hentry : leeCoordEquiv hY (Φ (leeCanonical hX (βσ x))) y ≠ 0 := by
    have h1 : Φ (Ψ (leeCanonical hX x)) = c • leeCanonical hY y := hxy
    rw [hx'', map_smul] at h1
    have h2 : Φ (leeCanonical hX (βσ x)) = (c₁⁻¹ * c) • leeCanonical hY y := by
      rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hc₁, one_smul]
    rw [h2, map_smul, leeCoordEquiv_leeCanonical, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one]
    exact mul_ne_zero (inv_ne_zero hc₁) hc
  -- the permutation of the components without crossings keeps the colours at the darts
  have hcol : ∀ d, (βσ x).1.colour (X.code.edgeOf d) = x.1.colour (X.code.edgeOf d) := fun d =>
    colour_eq_of_intertwines hX hX Ψ.toLinearMap (hΨdart d) (by
      rw [LinearEquiv.coe_coe, hx'', map_smul, leeCoordEquiv_leeCanonical, Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one]
      exact hc₁)
  exact ⟨x, y, c, (x.2.state_eq_of_colour_eq (βσ x).2 hcol).symm.trans (hor (βσ x) y hentry hy),
    hy, hc, hxy⟩

end KhovanovB
