/-
Full dualisability of the opposite net and of isomorphic nets.
-/
import Canon.Lemmas.ConformalNet.Dual.DoubleReverse

/-!
# Full dualisability of isomorphic and of opposite nets

Full dualisability depends on a net only up to isomorphism, and a net is fully dualisable exactly
when the opposite net is: the evaluation and coevaluation defects are the same, the factors of the
tensor products being exchanged.

## Main results

* `FurtherNotions.ConformalNets.isFullyDualizable_of_iso`: isomorphic nets.
* `FurtherNotions.ConformalNets.isFullyDualizable_reverse_iff`: the opposite net.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {A A' B B' T : Net}

/-- **Isomorphic factors give the same tensor product.** -/
theorem exists_tensorProduct_congr (τ : Net.TensorProduct A B T)
    (φ : ∀ I, NormalStarAlgHom (A.alg I).alg (A'.alg I).alg)
    (hφ : ∀ I, Function.Bijective (φ I).toStarAlgHom)
    (hn : ∀ {I J : Interval} (f : Interval.Emb I J) x, φ J (A.map f x) = A'.map f (φ I x))
    (ψ : ∀ I, NormalStarAlgHom (B.alg I).alg (B'.alg I).alg)
    (hψ : ∀ I, Function.Bijective (ψ I).toStarAlgHom)
    (hm : ∀ {I J : Interval} (f : Interval.Emb I J) y, ψ J (B.map f y) = B'.map f (ψ I y)) :
    ∃ τ₂ : Net.TensorProduct A' B' T,
      (∀ I z x, τ₂.iso I z = leftFactor _ (φ I x) → τ.iso I z = leftFactor _ x) ∧
        ∀ I z y, τ₂.iso I z = rightFactor _ (ψ I y) → τ.iso I z = rightFactor _ y := by
  obtain ⟨τ₁, h₁, h₂⟩ := τ.exists_congrRight ψ hψ hm
  obtain ⟨τ₂, h₃, h₄⟩ := τ₁.swap.exists_congrRight φ hφ hn
  exact ⟨τ₂.swap, fun I z x h => (h₁ I z x).1 (τ₁.swap_iso_eq_rightFactor_iff.1
    ((h₄ I z x).1 (τ₂.swap_iso_eq_leftFactor_iff.1 h))), fun I z y h => (h₂ I z y).1
    (τ₁.swap_iso_eq_leftFactor_iff.1 ((h₃ I z _).1 (τ₂.swap_iso_eq_rightFactor_iff.1 h)))⟩

/-- **Isomorphic nets have the same evaluation and coevaluation defects**: full dualisability
depends on a net only up to isomorphism. -/
theorem isFullyDualizable_of_iso (φ : ∀ I, NormalStarAlgHom (A.alg I).alg (A'.alg I).alg)
    (hφ : ∀ I, Function.Bijective (φ I).toStarAlgHom)
    (hn : ∀ {I J : Interval} (f : Interval.Emb I J) x, φ J (A.map f x) = A'.map f (φ I x))
    (h : A.IsFullyDualizable) : A'.IsFullyDualizable := by
  obtain ⟨T, T', τ, τ', r, s, r', s', a₁, a₂, b₁, b₂, hr, hs, hD⟩ := h
  obtain ⟨τ₁, h₁, h₂⟩ := exists_tensorProduct_congr τ φ hφ hn (B := A.reverse) (B' := A'.reverse)
    (fun I => φ I.reverse) (fun I => hφ I.reverse) fun f => hn f.reverse
  obtain ⟨τ₂, h₃, h₄⟩ := exists_tensorProduct_congr τ' (A := A.reverse) (A' := A'.reverse)
    (fun I => φ I.reverse) (fun I => hφ I.reverse) (fun f => hn f.reverse) φ hφ hn
  obtain ⟨e, he, hm, hw, hb⟩ := hr
  obtain ⟨e', he', hm', hw', hb'⟩ := hs
  refine ⟨T, T', τ₁, τ₂, r, s, r', s', a₁, a₂, b₁, b₂, ⟨fun I => (φ _).comp (e I),
    fun I => (hφ _).comp (he I), fun f G hG x => (congrArg (φ _) (hm f G hG x)).trans (hn _ _),
    fun {K I} g g' hg z x hz => ?_, fun {K I} g g' hg z y hz => ?_⟩, ⟨fun I => (φ _).comp (e' I),
    fun I => (hφ _).comp (he' I), fun f G hG x => (congrArg (φ _) (hm' f G hG x)).trans (hn _ _),
    fun {K I} g g' hg z x hz => ?_, fun {K I} g g' hg z y hz => ?_⟩, hD⟩
  · obtain ⟨x, rfl⟩ := (hφ K).2 x
    exact (congrArg (φ _) (hw g g' hg z x (h₁ K z x hz))).trans (hn _ _)
  · obtain ⟨y, rfl⟩ := (hφ K.reverse).2 y
    exact (congrArg (φ _) (hb g g' hg z y (h₂ K z y hz))).trans (hn _ _)
  · obtain ⟨x, rfl⟩ := (hφ K.reverse).2 x
    exact (congrArg (φ _) (hw' g g' hg z x (h₃ K z x hz))).trans (hn _ _)
  · obtain ⟨y, rfl⟩ := (hφ K).2 y
    exact (congrArg (φ _) (hb' g g' hg z y (h₄ K z y hz))).trans (hn _ _)

/-- The opposite of a fully dualisable net is fully dualisable, with the same defects. -/
theorem isFullyDualizable_reverse (h : A.IsFullyDualizable) : A.reverse.IsFullyDualizable := by
  obtain ⟨T, T', τ, τ', r, s, r', s', a₁, a₂, b₁, b₂, hr, hs, hD⟩ := h
  obtain ⟨τ₁, hl, hrt⟩ := τ.swap.exists_doubleReverse
  obtain ⟨τ₂, hl', hrt'⟩ := τ'.exists_doubleReverse
  exact ⟨T, T', τ₁, τ₂.swap, r, s, r', s', a₁, a₂, b₁, b₂,
    hr.reverse (fun I z y hz => τ.swap_iso_eq_leftFactor_iff.1 ((hl I z y).1 hz))
      fun I z x hz => τ.swap_iso_eq_rightFactor_iff.1 ((hrt I z x).1 hz),
    hs.reverse (fun I z x hz => (hrt' I z x).1 (τ₂.swap_iso_eq_leftFactor_iff.1 hz))
      fun I z y hz => (hl' I z y).1 (τ₂.swap_iso_eq_rightFactor_iff.1 hz), hD⟩

/-- **A net is fully dualisable exactly when the opposite net is.** -/
theorem isFullyDualizable_reverse_iff : A.reverse.IsFullyDualizable ↔ A.IsFullyDualizable := by
  refine ⟨fun h => isFullyDualizable_of_iso (A := A.reverse.reverse)
    (fun I => A.normalMapHom I.ofDoubleReverse (Interval.Emb.isPreserving_incl _ _))
    (fun I => A.bijective_map_of_inverse _ I.toDoubleReverse I.toDoubleReverse_comp_ofDoubleReverse
      I.ofDoubleReverse_comp_toDoubleReverse) (fun {I J} f x => ?_) (isFullyDualizable_reverse h),
    isFullyDualizable_reverse⟩
  refine ((A.map_comp _ _ _).symm.trans ?_).trans (A.map_comp _ _ _)
  refine congrArg (fun g => A.map g x) (Interval.Emb.ext (funext fun t => Subtype.ext ?_))
  show - -(f ⟨- -(t : ℝ), _⟩ : ℝ) = f ⟨t, _⟩
  simp only [neg_neg]

end FurtherNotions.ConformalNets

end
