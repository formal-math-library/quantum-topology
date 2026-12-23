/-
Sections that commute with the moment matrices, over the points that extend a stable point.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.CoordinateRing
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.ExtendPoint
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FibreSection
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SimplePoints.TangentVectors

/-!
# Sections over the points of the framed quiver

A stable point of the classical fibre of `ξ` extends to points of the framed quiver that vanish at
the reverses of the new arrows.  The moment matrices at the old vertices do not depend on the values
at the new arrows, so these points have the same deformations as the stable point.

## Main results

* `FurtherProofs.QuiverAzumaya.exists_section_of_frames`: surjections onto the base change along
  such a point have sections which commute with the moment matrices at the old vertices.
-/

noncomputable section

open Matrix QuantumGroup SourceTargetQuiver FurtherTheory.QuiverAzumaya TrivSqZeroExt
open scoped DualNumber

namespace FurtherProofs.QuiverAzumaya

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {v₀ : Q.I₀} [DecidableEq Q.I₀]
  [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)] {q : ℂˣ} {ℓ : ℕ}
  {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ} {M : Type} [AddCommGroup M]
  [Module (DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀)) M]
  {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ} {ξ : Q.I₀ → ℂˣ}

omit [Fintype Q.I₀] [LinearOrder (Frame d)] in
/-- The moment matrices at a point of the fibre. -/
theorem apply_momentMap (hx : ∀ z ∈ reductionFibre ℓ ξ, x z = 0) (v : Q.I₀) (i k : Fin (d v)) :
    x (FramedCoordinateRing.momentMap ℂ Q d v i k) = if i = k then (ξ v : ℂ) ^ ℓ else 0 := by
  have h := hx _ (Ideal.subset_span ⟨v, i, k, rfl⟩)
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h
  refine h.trans ?_
  simp [Matrix.one_apply, apply_ite x]

/-- **Sections over the extensions of a stable point** that commute with the moment matrices at the
old vertices. -/
theorem exists_section_of_frames (hx : ∀ z ∈ reductionFibre ℓ ξ, x z = 0)
    (hs : FramedCoordinateRing.IsStablePoint 0 x) {T B' : Type} [CommRing T] [Algebra ℂ T] [Ring B']
    [Algebra ℂ B'] [Algebra T B']
    {y' : FramedCoordinateRing ℂ (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ] T}
    {j' : DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ] B'}
    (h : IsFibre hℓ hℓ1 hq y' j')
    (h₁ : ∀ a i k, y' (oldFamily (FramedCoordinateRing.gen ℂ (frameQuiver d v₀) _) a i k) =
      algebraMap ℂ T (x (FramedCoordinateRing.gen ℂ Q d a i k)))
    (h₂ : ∀ c i k,
      y' (FramedCoordinateRing.gen ℂ (frameQuiver d v₀) _ (.inr (frame d v₀ c)) i k) = 0)
    (hM : ∀ v i k (m : M), frobeniusEmbedding (frameQuiver d v₀) (frameDim d v₀) hℓ hℓ1 hq
        (FramedCoordinateRing.momentMap ℂ (frameQuiver d v₀) _ (Sum.inl v) i k) • m =
      algebraMap ℂ (DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀))
        (if i = k then (ξ v : ℂ) ^ ℓ else 0) • m)
    (π : M →+ B') (hπ : Function.Surjective π)
    (hπc : ∀ (c : ℂ) m, π (algebraMap ℂ
      (DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀)) c • m) = c • π m)
    (hπμ : ∀ v i k m, π (DetLocalizedQuantumQuiverAlgebra.momentMap q (frameQuiver d v₀)
        (frameDim d v₀) (Sum.inl v) i k • m) =
      j' (DetLocalizedQuantumQuiverAlgebra.momentMap q (frameQuiver d v₀) (frameDim d v₀)
        (Sum.inl v) i k) * π m) :
    ∃ s : B' →+ M, (∀ b, π (s b) = b) ∧
      (∀ (c : ℂ) b, s (c • b) = algebraMap ℂ
        (DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀)) c • s b) ∧
      ∀ v i k b, s (j' (DetLocalizedQuantumQuiverAlgebra.momentMap q (frameQuiver d v₀)
          (frameDim d v₀) (Sum.inl v) i k) * b) =
        DetLocalizedQuantumQuiverAlgebra.momentMap q (frameQuiver d v₀) (frameDim d v₀)
          (Sum.inl v) i k • s b := by
  -- a point is known by its values at the arrows
  have hext : ∀ {T' : Type} [CommRing T'] [Algebra ℂ T']
      {y y'' : FramedCoordinateRing ℂ (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ] T'},
      (∀ a i k, y (oldFamily (FramedCoordinateRing.gen ℂ (frameQuiver d v₀) _) a i k) =
        y'' (oldFamily (FramedCoordinateRing.gen ℂ (frameQuiver d v₀) _) a i k)) →
      (∀ c i k, y (FramedCoordinateRing.gen ℂ _ _ (.inl (frame d v₀ c)) i k) =
        y'' (FramedCoordinateRing.gen ℂ _ _ (.inl (frame d v₀ c)) i k)) →
      (∀ c i k, y (FramedCoordinateRing.gen ℂ _ _ (.inr (frame d v₀ c)) i k) =
        y'' (FramedCoordinateRing.gen ℂ _ _ (.inr (frame d v₀ c)) i k)) → y = y'' := by
    intro T' _ _ y y'' h h' h''
    refine framed_algHom_ext ?_
    rintro ((e | c) | (e | c)) i k
    exacts [h (.inl e) i k, h' c i k, h (.inr e) i k, h'' c i k]
  let u (u : FramePlace (frameDim d v₀) (frame d v₀)) : T :=
    y' (FramedCoordinateRing.gen ℂ _ _ (.inl (frame d v₀ u.1)) u.2.1 u.2.2)
  obtain ⟨y, hy₁, hy₂, hy₃, hy₄, -⟩ := exists_extendPoint ((Algebra.ofId ℂ T).comp x) u
  obtain rfl : y' = y := hext (fun a i k => (h₁ a i k).trans (hy₁ a i k).symm)
    (fun c i k => (hy₂ c i k).symm) fun c i k => (h₂ c i k).trans (hy₃ c i k).symm
  refine h.exists_section (v := Sum.inl) Sum.inl_injective (ξ := ξ)
    (fun w i k => (hy₄ w i k).trans (congrArg (algebraMap ℂ T) (apply_momentMap hx w i k)))
    (fun r hr => ?_) hM π hπ hπc hπμ
  obtain ⟨D, hD, hDr⟩ := exists_tangent ξ hx hs r hr
  have hD1 : D 1 = 0 := by simpa using hD 1 1
  let f : FramedCoordinateRing ℂ Q d →ₗ[ℂ] T[ε] :=
    (inlAlgHom ℂ T T).toLinearMap ∘ₗ Algebra.linearMap ℂ T ∘ₗ x.toLinearMap +
      (inrHom T T).restrictScalars ℂ ∘ₗ Algebra.linearMap ℂ T ∘ₗ D
  have hf : ∀ z, (f z).fst = algebraMap ℂ T (x z) := fun z => add_zero _
  have hf' : ∀ z, (f z).snd = algebraMap ℂ T (D z) := fun z => zero_add _
  let x₁ : FramedCoordinateRing ℂ Q d →ₐ[ℂ] T[ε] := AlgHom.ofLinearMap f
    (by ext <;> simp [hf, hf', hD1])
    fun z z' => by ext <;> simp [hf, hf', hD, mul_comm]
  obtain ⟨y, hy₁', hy₂', hy₃', hy₄', -⟩ := exists_extendPoint x₁ fun p => inl (u p)
  refine ⟨y, fun z => ?_, fun w i k => ?_⟩
  · refine DFunLike.congr_fun (hext (y := (fstHom ℂ T T).comp y) (fun a i k => ?_) (fun c i k => ?_)
      fun c i k => ?_) z
    · exact (congrArg fst (hy₁' a i k)).trans ((hf _).trans (h₁ a i k).symm)
    · exact (congrArg fst (hy₂' c i k)).trans (hy₂ c i k).symm
    · exact (congrArg fst (hy₃' c i k)).trans (h₂ c i k).symm
  · exact (congrArg snd (hy₄' w i k)).trans ((hf' _).trans (congrArg _ (hDr w i k)))

end FurtherProofs.QuiverAzumaya

end
